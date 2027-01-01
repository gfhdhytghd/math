"""Exact certificate check for F7a. Python 3.9+, standard library only.

See f7a.md for the reduction, admissible region and contradiction.
The variables in the polynomial ring below are z, X, Y, w, in this order.
"""
import csv
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
ONE = {(0, 0, 0, 0): 1}
BITS = 160


def require(ok, message):
    if not ok:
        raise ValueError(message)


def cells():
    """Each chain covers a closed trapezoid, including the two endpoints."""
    for sign, prefix, cap, ends in [
        (1, "P", F(7, 31), [-251, -180, -140, -113, -45, -27, -12, -5, 70]),
        (-1, "M", F(13, 100), [-251, -185, -105, -17]),
    ]:
        xs = [F(x, 1000) for x in ends] + [cap]
        number = 0
        for lo, hi in zip(xs, xs[1:]):
            require(lo < hi <= cap, "invalid strip")
            cuts = [None, cap]  # None denotes eta = 0
            if sign == 1 and lo == F(-12, 1000):
                cuts.insert(1, F(1, 10))  # xi + eta = 1/10
            for lower, upper in zip(cuts, cuts[1:]):
                vertices = [(x, 0 if c is None else c - x)
                            for x in [lo, hi] for c in [lower, upper]]
                require(all(y >= 0 for x, y in vertices), "negative ordinate")
                require(lower is None or lower < upper, "invalid slice")
                number += 1
                yield f"{prefix}{number:02d}", sign, vertices


def read_table(path):
    out = defaultdict(dict)
    with path.open(encoding="ascii", newline="") as stream:
        rows = csv.reader(stream)
        require(next(rows) == ["cell", "z", "k", "J", "V", "H", "coefficient"],
                "incorrect header")
        for label, *fields in rows:
            a, b, c, d, n, coeff = map(int, fields)
            key = (a, b, c, d, n)
            require(key not in out[label] and coeff and min(key) >= 0 and n <= 3,
                    f"bad monomial {label} {key}")
            out[label][key] = coeff
    return out


def add_to(total, poly, multiple=1):
    for k, v in poly.items():
        total[k] += multiple * v


def mul(left, right):
    p = defaultdict(int)
    for (a, b, c, d), v in left.items():
        for (i, j, k, h), u in right.items():
            p[a+i, b+j, c+k, d+h] += u * v
    return {k: v for k, v in p.items() if v}


def powers(poly, high):
    result = [ONE]
    for _ in range(high):
        result.append(mul(result[-1], poly))
    return result


def expand(p, sign):
    """Return the Laurent coefficients of scale * D^M * P and the scale."""
    _, bmax, cmax, _, m = map(max, zip(*p))
    k = {(0, 0, 1, 0): sign, (0, 1, 0, 0): -1}
    j4 = {(0, 0, 2, 0): 4, (-2, 0, 0, 0): 3}
    dx = {(0, 0, 0, 0): 2, (-1, -1, 0, 0): -1}
    dy = {(0, 0, 0, 0): 2, (-1, 0, -1, 0): -1}
    d16 = mul(mul(dx, dx), mul(dy, dy))
    numerator = {(i-4, -2, -2, 0): 1 for i in range(6)}
    numerator[-4, -2, -2, 1] = 1  # H * D
    kp, jp = powers(k, bmax), powers(j4, cmax)
    np, dp = powers(numerator, m), powers(d16, m)
    grouped = [defaultdict(int) for _ in range(m+1)]
    for (a, b, c, d, n), coeff in p.items():
        # z^a * V^d, with V = 2 sign z Y
        v = {(a+d, 0, d, 0): (2*sign)**d}
        monomial = mul(mul(v, kp[b]), jp[c])
        add_to(grouped[n], monomial, coeff * 4**(cmax-c) * 16**n)
    output = defaultdict(int)
    for n, row in enumerate(grouped):
        row = {k: v for k, v in row.items() if v}
        add_to(output, mul(row, mul(np[n], dp[m-n])))
    return {k: v for k, v in output.items() if v}, 4**cmax * 16**m


def mod_three(p, sign):
    k = (1-sign)//2
    return sum(v * k**b * (-sign)**d * (-1)**n
               for (a, b, c, d, n), v in p.items()) % 3


def bound(poly, scale, vertices, log_floor=288):
    """Each exponent is affine. Round every term up to a dyadic bound."""
    total = 0
    for (a, b, c, h), v in poly.items():
        exponent = max(a + b*x + c*y + h*(F(5, 2)-x-y) for x, y in vertices)
        require(exponent < 0, f"nonnegative exponent {exponent}")
        gain = min(BITS, (-log_floor*exponent) // 1)
        total += abs(v) << (BITS-gain)
    return F(total, scale << BITS)


def verify(path, regions=cells, log_floor=288):
    table = read_table(path)
    require(set(table) == {label for label, _, _ in regions()}, "wrong set of cells")
    print("cell  terms  expanded  mod3  upper_bound")
    for label, sign, vertices in regions():
        p = table[label]
        r = mod_three(p, sign)
        require(r, f"{label} vanishes modulo three")
        poly, scale = expand(p, sign)
        upper = bound(poly, scale, vertices, log_floor)
        require(upper < F(1, 2), f"{label} insufficient bound {upper}")
        limit = -((-1000000 * upper) // 1)
        print(f"{label:4} {len(p):6} {len(poly):9} {r:5}  {limit}/1000000")
    print(f"Verified {len(table)} cells, {sum(map(len, table.values()))} input terms.")


if __name__ == "__main__":
    verify(HERE / "f7a-polynomials.csv")
