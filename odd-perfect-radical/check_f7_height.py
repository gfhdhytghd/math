"""Check the F7 large-denominator bounds using exact integer arithmetic.

Run in this directory with Python 3.9 or later. No third-party packages.
"""
import csv
from collections import defaultdict
from functools import lru_cache

from check_f5 import HERE, add, require, residue, scaled, term

HEADER = ("piece", "A", "L", "C", "z", "W", "V", "P", "E", "coefficient")
BITS = 512


def read(prefix="f7-height"):
    polys = defaultdict(dict)
    with (HERE / f"{prefix}-polynomials.csv").open(encoding="ascii", newline="") as f:
        rows = csv.reader(f)
        require(tuple(next(rows)) == HEADER, "wrong coefficient header")
        for row in rows:
            require(len(row) == len(HEADER), "wrong monomial length")
            label, *key, coeff = map(int, row)
            key = tuple(key)
            require(min(key) >= 0 and coeff and key not in polys[label], "bad monomial")
            polys[label][key] = coeff
    with (HERE / f"{prefix}-cells.csv").open(encoding="ascii", newline="") as f:
        rows = csv.reader(f)
        require(next(rows) == ["u0", "u1", "l0", "l1", "piece"], "wrong cell header")
        cells = [tuple(map(int, row)) for row in rows]
    require(set(polys) == {r[-1] for r in cells}, "unmatched polynomials")
    return polys, cells


def coverage(cells):
    """u and l are in units of 1/10000. Each strip is covered to its upper u."""
    require(5**44 * 500 > 2006 * 2**99, "constant 99")
    require(5**42 * 800 > 2006 * 2**94, "constant 94")
    bands = defaultdict(list)
    for a, b, c, d, _ in cells:
        require(5000 <= a < b <= 6900 and 0 <= c < d <= b, "bad rectangle")
        require(a >= 6667 or b <= 6667, "cell crosses threshold")
        bands[a, b].append((c, d))
    cursor = 5000
    for (a, b), intervals in sorted(bands.items()):
        require(a == cursor, "gap or overlap in u")
        cursor = b
        x = 0
        for c, d in sorted(intervals):
            require(c == x, "gap or overlap in l")
            x = d
        require(x == b, "last l endpoint missing")
    require(cursor == 6900, "last u endpoint missing")


def mul(a, b):
    # z, L, A, X with X^2 = L F7(z)
    products = defaultdict(int)
    for (i, j, k, r), v in a.items():
        for (s, t, u, q), w in b.items():
            if r + q == 2:
                for n in range(7):
                    products[i+s+n, j+t+1, k+u, 0] += v*w
            else:
                products[i+s, j+t, k+u, r+q] += v*w
    return {k: v for k, v in products.items() if v}


def generators():
    # In the common monomial representation the third slot now represents A.
    one, A, L, z, X = term(), term(alpha=1), term(L=1), term(z=1), term(X=1)
    T = add(mul(add(A, one), L), one)
    C = mul(term(z=-1), add(mul(T, T), scaled(L, -1)))
    w = mul(term(z=-1), add(X, T))
    W = mul(term(L=-1), add(w, scaled(C, -1)))
    Z = add(mul(w, w), scaled(mul(L, add(term(z=4), term(z=3), term(z=2), z, one)), -1))
    V = mul(term(L=-1), add(Z, scaled(mul(C, C), -1)))
    P = one
    for _ in range(6):
        P = add(mul(P, C), one)
    E = mul(term(L=-1, alpha=-1), add(term(z=5), term(z=4), term(z=3), term(z=2), z, one, w))
    return C, W, V, mul(term(L=-1), P), E


BASIS = generators()


@lru_cache(None)
def product(powers):
    if not any(powers):
        return term()
    idx = next(i for i, n in enumerate(powers) if n)
    prev = list(powers)
    prev[idx] -= 1
    return mul(product(tuple(prev)), BASIS[idx])


def expand(poly):
    out = defaultdict(int)
    for (a, l, c, z, w, v, p, e), coeff in poly.items():
        for (i, j, k, r), mult in product((c, w, v, p, e)).items():
            out[i+z, j+l, k+a, r] += mult * coeff
    return {key: value for key, value in out.items() if value}


def bound(q, a, b, c, d):
    total = 0
    for (i, j, k, r), coeff in q.items():
        require(r in (0, 1), "X^2 not reduced")
        # The l coefficient has fixed sign. Only one endpoint is needed.
        l = d if 2*j+r >= 2*k else c
        const = 20000*(i+3*r)+(2*j+r-2*k)*l
        gains = []
        for u in (a, b):
            num = const+2*k*u  # 20000 times the exponent
            require(num < 0, "nonnegative exponent")
            if u <= 6667:
                gains.append((-297*num) // (2*(50000-6*u)))
            else:
                gains.append((-94*num) // (2*(15000-2*u)))
        gain = min(BITS, *gains)
        total += (abs(coeff)*(1000+r)) << (BITS-gain)
    den = 1000 << BITS
    require(0 < total < den, "bound failed")
    return (total*10**6+den-1)//den


def main():
    polys, cells = read()
    coverage(cells)
    print("piece / inputs / reduced / cells / mod 2 / mod 3 / upper ppm")
    for label, p in sorted(polys.items()):
        a2 = residue(p, (1, 1, 0, 1, 0, 1, 1, 0), 2)
        a3 = residue(p, (1, 1, -1, 1, 0, 1, 1, -1), 3)
        require(a2 or a3, "lost nonzero residue")
        q = expand(p)
        limits = [bound(q, *cell) for *cell, k in cells if k == label]
        print(label, len(p), len(q), len(limits), a2, a3, max(limits))
    print(f"Verified {len(cells)} cells, {len(polys)} polynomials, "
          f"{sum(map(len, polys.values()))} input terms.")


if __name__ == "__main__":
    main()
