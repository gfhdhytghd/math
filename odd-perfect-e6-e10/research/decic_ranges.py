"""Exact scalar tests for e10-abc, including strict boundary cases."""

from collections import Counter
from fractions import Fraction as F

from linear import coordinates, eliminate


def claims():
    R, P, Q, r, E, s, k, K, t, l, n = coordinates(11)
    g, omega = 2*r+E, 2*P-Q
    base = [5*R > 11, P <= 10, 4*Q <= 20*R+P, Q <= 2*P, 2*R+8+g <= Q]
    for bad in [7*Q > 40*R+omega, 2*g > 6*R-11, g > 12-2*R]:
        yield 'integer bound', base+[bad]

    # Section 3: the weak inequality from repeated W contributions suffices.
    low = [R > 2, g < 4, 2*g < R+4, 2*s >= 2*R+k, s >= R+k-1,
           K+s <= 4*r+E, s+l <= n, n-4*t <= E]
    for bad in [r >= 2, r-t >= 1, K+k >= 5]:
        yield 'QE projection', low+[bad]
    six = low+[K+k >= 4, K+k <= 4, 3*(r-t) >= 2]
    for bad in [k <= 0, E >= 1]:
        yield 'QE six', six+[bad]
    for case in [k <= 1, k >= 2]:
        yield 'QE fourth', six+[case, n <= 3*E]
    fourth = six+[n <= 4*t, k >= 1]
    for bad in [l >= 1, k >= 3, 3*(s-R+l) >= 4]:
        yield 'QE fourth', fourth+[bad]
    for M, fee, excess in [(1, F(7, 4), F(5, 12)), (2, F(3, 2), F(1, 6))]:
        for bad in [2*(r-t)+E >= fee, E >= excess]:
            yield 'QE cost', fourth+[k >= M, bad]
    for side in [g >= 4, 2*g >= 4+R]:
        for bad in [R < 3, R > 4, 2*g < 4+R, 3*Q < 10*R+2*P]:
            yield 'QE range and exclusion', base+[side,bad]

    # Section 4: under g < 3 and K >= 2, r >= 1. For K = 2 we charge at
    # least one sixth-or-higher share, even with unbounded exponents.
    small = [g < 3, r >= 1]
    for bad in [2*r >= 3, E >= 1]:
        yield 'QQ small', small+[bad]
    mixed = small+[4*r >= 5, E >= F(1, 3)]
    for bad in [2*E >= 1, 6*g < 17]:
        yield 'QQ mixed', mixed+[bad]
    high = small+[3*E >= 2, 6*g < 17]
    yield 'QQ high', high+[12*r >= 13]
    yield 'QQ high', high+[E >= 2*(5-4*r)]
    yield 'QQ four', small+[2*t >= 1, r-t >= F(3, 4), 2*E >= 1]
    for m in (3, 4):
        yield 'QQ four', small+[g >= m-F(1, 2)+2*F(4-m, 3)]
    ranges = [(F(5, 2), F(147, 52), F(19, 4)),
              (F(17, 6), F(445, 156), F(55, 12)),
              (F(3), F(37, 13), F(9, 2)), (F(3), F(17, 6), F(9, 2))]
    for m, (fee, lo, hi) in enumerate(ranges, 1):
        rows = base+[2*g >= 6-m+omega+E]
        yield 'QQ balance', rows+[26*R < 62-m+5*g]
        if m == 1:
            yield 'QQ one', rows+[g < fee]
        for bad in [R < lo, R > hi]:
            yield 'QQ range', rows+[g >= fee,bad]
            yield 'QQ high cost', base+[g >= 4,bad]
    # Section 5: QQ closure after importing the joint disk bound and repeats.
    final = [omega >= 0, 3*R >= 8+g, omega > 4*R+g-16, 11*g+3*E < 32]
    for more in [[g >= 3], [6*g >= 17, 3*E >= 1], [2*g >= 5+omega]]:
        yield 'QQ exclusion', final+more


def verify(emit=None):
    counts = Counter()
    for case, rows in claims():
        proof = eliminate(rows)
        if not proof:
            raise ArithmeticError((case, counts[case]))
        counts[case] += 1
        if emit:
            emit('e10-ranges', (case, counts[case]), rows, proof)
    print(f'e10: integer-only ranges and conditional closures, {sum(counts.values())} certificates')


if __name__ == '__main__':
    verify()
