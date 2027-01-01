"""F5 single triple-share certificate. Use Python 3.9+, integer operations only."""
from collections import defaultdict

from check_f5_weight import BITS, expand, read, require, residue


def coverage(cells):
    # Coordinates are scaled by 10,000. The target is
    # .770 <= u <= .940, (128u - 78)/45 < l <= u.
    require(83 * 9400 > 78 * 10000, "right endpoint")
    by_band = defaultdict(list)
    for a, b, c, d, _ in cells:
        require(7700 <= a < b <= 9400 and 0 <= c < d <= b, "bad cell")
        by_band[a, b].append((c, d))
    last = 7700
    for (a, b), intervals in sorted(by_band.items()):
        require(a == last, "horizontal gap or overlap")
        left = min(intervals)[0]
        require(45 * left <= 128 * a - 780000, "missed lower edge")
        for c, d in sorted(intervals):
            require(left == c, "vertical gap or overlap")
            left = d
        require(left == b, "missed diagonal")
        last = b
    require(last == 9400, "right edge missing")


def bound(q, a, b, c, d):
    total = 0
    for (i, j, k, r), coeff in q.items():
        require(r in (0, 1), "X^2 not reduced")
        # 20,000 times the maximal exponent. Here only z > 2^230 is used.
        num = 20000 * (i + 2*r) + max(2*k*a, 2*k*b)
        num += max((2*j+r-2*k)*c, (2*j+r-2*k)*d)
        require(num < 0, "nonnegative exponent")
        gain = min(BITS, (-230*num)//20000)
        total += (abs(coeff)*(1000+r)) << (BITS-gain)
    den = 1000 << BITS
    require(0 < total < den, "absolute bound failed")
    return (total*10**6+den-1)//den


def main():
    polys, cells = read("f5-triple")
    coverage(cells)
    print("piece / inputs / reduced / cells / mod 2 / mod 3 / upper ppm")
    for label, p in sorted(polys.items()):
        a2 = residue(p, (1, 1, 0, 1, 0, 1, 1, 0), 2)
        a3 = residue(p, (1, -1, -1, 1, -1, 1, -1, -1), 3)
        require(a2 or a3, "lost nonzero residue")
        q = expand(p)
        limits = [bound(q, *cell) for *cell, k in cells if k == label]
        print(label, len(p), len(q), len(limits), a2, a3, max(limits))
    print(f"Verified {len(cells)} cells, {len(polys)} polynomials, "
          f"{sum(map(len, polys.values()))} input terms.")


if __name__ == "__main__":
    main()
