"""Check the six F5 inequalities. Python 3.9+, standard library only.

The algebra uses z, L, alpha, X=Lp with X^2 = L (1+z+...+z^4).
Every bound is rational. The short proof of the tail estimate is in f5-height.md.
"""
import csv
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
ENDS = (0, 1900, 2985, 3600, 4350, 5700, 7750)
CAP = F(31, 40)
ORDER = 10
LOWER_BITS = 230
TAGS = ("piece", "alpha", "L", "C", "z", "W", "V", "P", "coefficient")


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def read(path):
    pieces = [{} for _ in ENDS[1:]]
    with path.open(encoding="ascii", newline="") as f:
        reader = csv.reader(f)
        require(tuple(next(reader)) == TAGS, "wrong columns")
        for row in reader:
            require(len(row) == len(TAGS), "wrong length")
            num, *powers, coefficient = map(int, row)
            require(1 <= num <= len(pieces), "wrong piece number")
            p = pieces[num - 1]
            key = tuple(powers)
            require(min(key) >= 0 and sum(key) <= 10, "invalid monomial")
            require(key not in p and coefficient, "duplicate or zero")
            p[key] = coefficient
    require(all(pieces), "missing polynomial")
    return pieces


def term(z=0, L=0, alpha=0, X=0):
    return {(z, L, alpha, X): 1}


def scaled(p, c):
    return {k: v*c for k, v in p.items()}


def add(*args):
    out = defaultdict(int)
    for p in args:
        for k, v in p.items():
            out[k] += v
    return {k: v for k, v in out.items() if v}


def mul(a, b):
    out = defaultdict(int)
    for (i, j, k, r), v in a.items():
        for (u, w, h, s), c in b.items():
            if r + s == 2:
                for d in range(5):
                    out[i+u+d, j+w+1, k+h, 0] += v*c
            else:
                out[i+u, j+w, k+h, r+s] += v*c
    return {k: v for k, v in out.items() if v}


def generators():
    one, alpha, L, z, X = term(), term(alpha=1), term(L=1), term(z=1), term(X=1)
    T = add(mul(alpha, L), one)
    C = mul(term(z=-1), add(mul(T, T), scaled(L, -1)))
    w = mul(term(z=-1), add(X, T))
    W = mul(term(L=-1), add(w, scaled(C, -1)))
    # Z = w^2 - L (z^2 + z + 1), equivalent to (2Tw-C+L)/z.
    Z = add(mul(w, w), scaled(mul(L, add(mul(z, z), z, one)), -1))
    V = mul(term(L=-1), add(Z, scaled(mul(C, C), -1)))
    P = one
    for _ in range(4):
        P = add(mul(P, C), one)
    return alpha, L, C, z, W, V, mul(term(L=-1), P)


BASIS = generators()


@lru_cache(maxsize=None)
def expand(key):
    if not any(key):
        return term()
    index = max(i for i, n in enumerate(key) if n)
    prev = list(key)
    prev[index] -= 1
    return mul(expand(tuple(prev)), BASIS[index])


def residue(p, values, prime):
    ans = 0
    for key, c in p.items():
        for n, x in zip(key, values):
            c *= pow(x, n, prime)
        ans += c
    return ans % prime


def series(d):
    # Each key (i, j, k) is the monomial z^i * L^(j/2) * alpha^k.
    coeff = [F(1)]
    for n in range(1, ORDER + 1):
        coeff.append((F(int(n <= 4)) - sum(coeff[j]*coeff[n-j] for j in range(1, n)))/2)
    main = defaultdict(F)
    tail = defaultdict(int)
    for (i, j, k, r), v in d.items():
        if r == 0:
            main[i, 2*j, k] += v
        else:
            require(r == 1, "unreduced X")
            for n, c in enumerate(coeff):
                main[i+2-n, 2*j+1, k] += v*c
            tail[i+2-ORDER-1, 2*j+1, k] += 4*abs(v)
    bounds = {a: abs(c) for a, c in main.items() if c}
    for a, c in tail.items():
        bounds[a] = bounds.get(a, 0) + c
    return bounds


def check(p, left, right):
    r2 = residue(p, (0, 1, 0, 1, 0, 1, 1), 2)
    r3 = residue(p, (-1, -1, -1, 1, -1, 1, -1), 3)
    require(r2 or r3, "lost nonvanishing certificate")
    expanded = add(*(scaled(expand(key), c) for key, c in p.items()))
    bounds = series(expanded)
    require(bounds, "empty expansion")
    total = F(0)
    highest = None
    for (i, j, k), c in bounds.items():
        require(k >= 0, "negative alpha power")
        power = max(i + j*x/2 + k*(CAP-x) for x in (left, right))
        require(power < 0, f"nonnegative power {power}")
        highest = power if highest is None else max(highest, power)
        bits = min(240, int(-LOWER_BITS*power))
        total += F(c)/(1 << bits)
    require(total < F(1, 2), f"bound failed {total}")
    return r2, r3, highest, (total*10**6).__ceil__()


def main():
    require(ENDS[0] == 0 and F(ENDS[-1], 10000) == CAP, "wrong endpoints")
    pieces = read(HERE / "f5-polynomials.csv")
    print("piece / 10000*log_z(L) / terms / mod 2 / mod 3 / max power / upper ppm")
    for i, p in enumerate(pieces):
        a, b = ENDS[i:i+2]
        require(a < b, "empty strip")
        print(i+1, (a, b), len(p), *check(p, F(a, 10000), F(b, 10000)))
    print(f"Verified {len(pieces)} intervals, {sum(map(len, pieces))} input terms.")


if __name__ == "__main__":
    main()
