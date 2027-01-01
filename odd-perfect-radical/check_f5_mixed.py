"""Verify the F5 mixed-row certificate. Python 3.9+, standard library only."""
from collections import defaultdict
from fractions import Fraction as F

from check_f7a import HERE, add_to, mul, powers, read_table, require


def cells():
    """Chord bounds for the maximum of two affine functions."""
    ends = [-251, -207, -167, -135, -100, -70, -40, -16, 0]
    for sign, prefix in [(1, "P"), (-1, "M")]:
        for number, (lo, hi) in enumerate(zip(ends, ends[1:]), start=1):
            vertices = []
            for t in (lo, hi):
                x = F(t, 1000)
                cap = max(F(-37, 1000)-x/2, F(6, 1000)-F(186, 1000)*x)
                vertices.extend([(x, s-x) for s in [F(-3, 1000), cap]])
            yield f"{prefix}{number:02d}", sign, vertices


def expand(p, sign):
    """Expand scale * D^m * P in z, X, Y, w. The four are formal variables."""
    _, bmax, cmax, _, m = map(max, zip(*p))
    k = {(0, 0, 1, 0): sign, (0, 1, 0, 0): -1}
    j4 = {(0, 0, 2, 0): 4, (-2, 0, 0, 0): 3}
    dx = {(0, 0, 0, 0): 2, (-1, -1, 0, 0): -1}
    dy = {(0, 0, 0, 0): 2, (-1, 0, -1, 0): -1}
    numerator = {(i-2, -1, -1, 0): 1 for i in range(4)}
    numerator[-2, -1, -1, 1] = 1
    kp, jp = powers(k, bmax), powers(j4, cmax)
    np, dp = powers(numerator, m), powers(mul(dx, dy), m)
    rows = [defaultdict(int) for _ in range(m+1)]
    for (a, b, c, d, n), coeff in p.items():
        v = {(a+d, 0, d, 0): (2*sign)**d}
        add_to(rows[n], mul(mul(v, kp[b]), jp[c]), coeff * 4**(cmax-c+n))
    output = defaultdict(int)
    for n, row in enumerate(rows):
        add_to(output, mul({k: v for k, v in row.items() if v}, mul(np[n], dp[m-n])))
    return {k: v for k, v in output.items() if v}, 4**(cmax+m)


def check(p, sign, vertices, log_floor, w_bound=None):
    k = (1-sign)//2
    r2 = sum(v * k**b * 0**n for (a, b, c, d, n), v in p.items()) % 2
    r3 = sum(v * k**b * (-sign)**d for (a, b, c, d, n), v in p.items()) % 3
    require(r2 or r3, "both residues vanish")
    poly, scale = expand(p, sign)
    require(poly, "empty expansion")
    total = 0
    for (a, b, c, h), v in poly.items():
        exponent = max(a+b*x+c*y+h*((3-x-y)/2 if w_bound is None else w_bound)
                       for x, y in vertices)
        require(exponent < 0, f"nonnegative exponent {exponent}")
        gain = min(200, int(-log_floor*exponent))
        total += abs(v) << (200-gain)
    bound = F(total, scale << 200)
    require(bound < F(1, 2), f"insufficient bound {bound}")
    return len(poly), r2, r3, (10**6 * bound).__ceil__()


def verify(path, regions=cells, log_floor=870):
    table = read_table(path)
    require(set(table) == {label for label, _, _ in regions()}, "wrong cell list")
    print("cell / terms / expanded / mod 2 / mod 3 / upper ppm")
    for label, sign, vertices in regions():
        p = table[label]
        print(label, len(p), *check(p, sign, vertices, log_floor))
    print(f"Verified {len(table)} cells, {sum(map(len, table.values()))} input terms.")


if __name__ == "__main__":
    verify(HERE / "f5-mixed-polynomials.csv")
