"""Recheck the common e10 route. Pure Python, exact dual certificates.

All variables in a linear check are nonnegative. Only the consequences of
the analytic and polynomial arguments are checked in this file.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, product

from binary import check_caps, check_large_q
from linear import coordinates, eliminate, validate


def certify(counts, emit, group, name, rows):
    proof = eliminate(rows)
    if proof is None:
        raise ArithmeticError((group, name, "no exact certificate"))
    validate(rows, proof)
    counts[group] += 1
    if emit:
        emit("e10-QE", (group, name), rows, proof)


def height_checks(counts, emit):
    R, P, Q, g, s, K, r, E, t, N, l = coordinates(11)
    base = [5*R > 11, P <= 10, Q < 2*P, Q >= 2*R+8+g]
    # The global proof gives 1/deg W of further saving. Even its weak
    # form suffices for all the row and height estimates below.
    start = base + [3*Q <= 10*R+2*P]
    delta, y = s-R, r-t
    inputs = [g >= 2*r+E, g <= 2*r+E, K+s <= 2*g-E, delta > 0,
              N >= s+l, N >= 4*t, E >= N-4*t, r >= t]
    tests = [
        [g >= 4], [g >= R/2+2], [3*g/2 >= R+F(13, 6)],
        [R <= 3, g > R], [9*R-5*g <= F(35, 3)],
        [s <= 2*g-F(8, 3), Q/2-s <= F(9, 2)],
        [s <= 2*g-F(8, 3), 3*Q/4-P/2-s+3*R/4 <= F(79, 12)],
    ]
    for j, test in enumerate(tests):
        certify(counts, emit, "global", j, start + test)
    tests = [
        [y >= 1], [K+delta+E >= 4], [K+delta > 3, E >= 1],
        [K+delta > 3, R <= 3], [K+delta > 3, E >= s/3],
        [N <= 4*t, 2*y+E >= 2-(delta+l)/2],
        [y >= F(2, 3), s > 2*g-F(8, 3)],
        [N <= 4*t, 2*y+E >= F(4, 3), s > 2*g-F(8, 3)],
        [N <= 4*t, y >= F(2, 3), E >= F(2, 3)-l/2],
        [N <= 4*t, y >= F(1, 2), delta+l >= 2],
    ]
    for j, test in enumerate(tests):
        certify(counts, emit, "rows", j, start + inputs + test)


def angle_checks(counts, emit):
    # The two small-o estimates in e10-angles and the fixed congruence for D.
    A, B, r, d, t = coordinates(5)
    y = r-t
    base = [B >= 1, B <= r, y >= 0, y < 1, A <= 1+r, A > B]
    # If B > 1+y all three rows supply T, and D then also has a
    # fixed residue modulo T. No r < 2 assumption is used.
    certify(counts, emit, "angle", "upper B", base+[B > 1+y, A-B >= t])
    base.extend([B <= 1+y, d <= 2*B-A, d >= 2*B-A, d >= F(1, 2), A-B >= 1])
    for label, bad in [("D=o(v)", A >= 2*B), ("L^2=o(v)", 2*d >= B),
                       ("v^3/u^2=o(1)", 3*B >= 2*A)]:
        certify(counts, emit, "angle", label, base+[bad])
    for a, b, c in product(range(2), repeat=3):
        if not a or not (b or c):
            continue
        if (b*c*(a+b+c)+a*(b+c)**2) % 2 != 1:
            raise ArithmeticError(("angle parity", a, b, c))
    # Independent identity check by interpolation. In (a,b,c,u,v,w), the
    # separate degrees are at most (1,4,4,1,4,4).
    for a, b, c, u, v, w in product(range(2), range(5), range(5), range(2),
                                  range(5), range(5)):
        L = b*w+c*v
        D = a*v*w+u*L
        C = a*c*(c*c-b*b)*v+L*(b*c*D-a*(2*c*c+b*b))
        E = b*c*D+a*L*L
        F0 = D*(v*v*w*w+v*v+w*w)-u*(b*w**3+c*v**3)
        if C*v*v*w*w+E*v*w*(c*w+b*v) != b*c*L*F0:
            raise ArithmeticError("angle identity")


def six_shares(counts, emit):
    # y >= 2/3 follows from (3,2,1) and the shift. Check all final charges
    # without any of the inequalities from the 11-adic argument.
    R, g, r, E, t, ell, delta, K, k, N = coordinates(10)
    y, s = r-t, R+delta
    start = [3*g <= 4*R-4, 2*g < R+4, g <= 2*r+E, g >= 2*r+E,
             K+s <= 2*g-E, delta > 0, 2*delta >= k, delta > k-1,
             N >= s+ell, N >= 4*t, E >= N-4*t]
    certify(counts, emit, "six shares", "at most four", start+[K+k >= 5])
    start.extend([K+k <= 4, K+k >= 4, y >= F(2, 3)])
    for name, extra in [
        ("positive k", [k <= 0]), ("charge", [E >= 1]),
        ("lower R", [R <= F(17, 5)]), ("only fourth powers", [E >= N/3]),
        ("ell", [N <= 4*t, k >= 1, ell >= 1]),
        ("k", [N <= 4*t, k >= 3]),
    ]:
        certify(counts, emit, "six shares", name, start + extra)
    for kk in (1, 2):
        rows = start+[N <= 4*t, k <= kk, k >= kk, ell <= 0]
        bound = F(7, 4) if kk == 1 else F(3, 2)
        certify(counts, emit, "available", kk, rows+[2*y+E >= bound])
        certify(counts, emit, "extra", kk, rows+[E >= bound-F(4, 3)])
        for m4 in range(5-kk):
            high = 4-kk-m4
            cost = (0, F(1, 2), F(3, 2), 2)[m4]
            certify(counts, emit, "exclusive", (kk, m4),
                    rows+[E >= F(high, 3), 2*y+E >= F(2*high, 3)+cost])


def binary_checks(counts, emit):
    m, M, S, a, j, c = coordinates(6)
    base = [m > 0, m <= 4*S, M <= 2*m, a <= 2*m-M, a >= 2*m-M]
    chosen = base + [5*S+m < 3*M/2]
    for label, extra in [
        ("M>5S", [M <= 5*S]), ("large Z", [m <= 2*a]),
        ("small A", [M < 6*S, a >= 2*S]),
    ]:
        certify(counts, emit, "binary", label, chosen + extra)
    # Large Z. Equality can hold only when p and Z^4 are proportional.
    certify(counts, emit, "binary", "large Z, equality", base+[
        m <= 2*a, 3*M >= 10*S+2*m, m < 4*S])
    # Both p and Z units. No lower bound on M/S is needed.
    base.extend([a > 0, M < 6*S, j <= 4*S-m, j >= 4*S-m,
                 c <= 6*S-M, c >= 6*S-M])
    for label, extra in [
        ("positive C", [c <= 0]), ("degree comparison", [a+2*j <= S+j]),
        ("descent degrees", [2*j >= 3*c, c+j > 2*j]),
        ("strict unit bound", [2*j < 3*c, 3*M >= 10*S+2*m]),
    ]:
        certify(counts, emit, "binary", label, base + extra)


def disk_checks(counts, emit):
    m, M, S, D, w, b, X, c = coordinates(8)
    a = 2*m-M
    sel = [m > 0, m <= 10*w, m <= 4*S, a >= 0, 2*S+D <= M,
           D >= S+w/2, D-3*S/4+F(79, 12)*w+17*b/20 < m+a/10]
    both = sel + [b >= a]
    for label, rows in [
        ("global w", sel + [6*w >= m]), ("large A", both + [36*a >= 11*m]),
        ("large q, unit H", sel + [2*D > m+S]),
        ("large q, large H", sel + [m <= 3*S, 2*m > 3*S+m]),
        ("large p, large W", both + [2*D > M/2+S]),
        ("large p, unit W, e=11F", both + [S > M-11*w]),
        ("large p, e<=F", both + [w > M/2-S]),
        ("units, derivative", both + [2*D > m+S]),
        ("units, high H and high W", both + [X > m-S, X <= a]),
        ("units, high H, e>=11F", both + [m <= 3*S+a, M > 3*S+m]),
        ("unit W, e<=F", sel + [w > m-S]),
        ("three powers", both + [c <= 4*S-m, 11*c <= 4*S, 2*a+2*c > 3*S]),
        ("two powers", both + [D > 2*S, 11*c <= 4*S, a+c > S]),
        ("large Z, B nonzero", both + [2*a >= m]),
    ]:
        certify(counts, emit, "eleven", label, rows)
    zero = both + [a <= 0, 4*b >= m]
    for label, extra in [
        ("large H", [b >= m-2*S]), ("small W bound", [9*w >= m]),
        ("small H bound", [30*D >= 11*m]),
        ("unit H, large W", [2*(3*D-m) >= 2*D-2*m/5]),
        ("unit H, unit W, large power", [2*D > m/2+m]),
        ("unit H, unit W, nonzero derivative", [D > m/2-w]),
        ("unit H, unit W, zero derivative", [D < w]),
    ]:
        certify(counts, emit, "eleven", label, zero + extra)


def row_patterns():
    result = set()
    for n in range(1, 5):
        for rows in combinations_with_replacement((1, 2, 3), n):
            if rows.count(3) > 1 or n-rows.count(1) > 2:
                continue
            if sum(rows) >= 6:
                result.add(rows[::-1])
    if result != {(3, 2, 1), (3, 1, 1, 1), (2, 2, 1, 1), (3, 2, 1, 1)}:
        raise ArithmeticError(result)
    # Check the deliberately weaker variant at the end of section 4.3:
    # do not yet exclude three equal heights. The stronger result of
    # section 4.2 is not needed for this part.
    main = set()
    for rows in result:
        for small in (0, 1):
            if small and rows[-1] != 1:
                continue
            big = rows[:-1] if small else rows
            if len(big) > 3:
                continue
            if len(big) == 3 and (3 in big or big.count(2) > 1):
                continue
            main.add((rows, small))
    if main != {((3, 2, 1), 1)}:
        raise ArithmeticError(main)
    return result


def verify(emit=None):
    check_caps()
    check_large_q()
    counts = Counter()
    for test in [height_checks, binary_checks, angle_checks, six_shares, disk_checks]:
        test(counts, emit)
    patterns = row_patterns()
    print(f'e10 common proof: {sum(counts.values())} linear certificates '
          f'{dict(counts)}, main 321, backup {sorted(patterns)}')
    return {("QE", K, k) for K, k in product(range(5), repeat=2) if K+k <= 5}


if __name__ == "__main__":
    verify()
