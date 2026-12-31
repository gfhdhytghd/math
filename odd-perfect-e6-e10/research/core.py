"""Exact scalar comparisons for e6-core.md. The divisibility claims, the
passage to limits and the abc/angle arguments are mathematical steps.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import sys

from linear import coordinates, eliminate


def systems():
    # Sections 2-4: each system denies one of the required bounds.
    x, y, t, w, b, d, l, rho = coordinates(8)
    for fee in (2*x, 3*x/2, 5*x/4, x/2+2*x/3+x/16):
        yield 'same column', [rho >= fee, rho < 59*x/48]
    small = [t > 0, b > 25*t/14, rho < 4*t/5, y >= t/2]
    for bad in (2*rho >= b, 2*rho >= 2*t, 2*rho >= 3*t/2+y,
                rho >= 3*t/4+t/12, rho >= 3*t/4+t/16):
        yield 'fourth power: multiple', small+[bad]
    for mode in ([rho >= 2*l/3], [4*w >= l, rho >= 5*w/2]):
        yield 'fourth power: one', small+mode+[l >= 32*t/25]
    yield 'fourth power: one', small+[2*w <= rho, w >= t/2]
    for bound in (t-y, 0*t, y-t, y+t-b):
        yield 'D=T', small+[2*y > t, y <= t, 2*bound >= t]
        yield 'D=Y', small+[y >= t, 25*y < 32*t, 2*bound >= t]
    # The small error of CI-Y-2 when y=t/2.
    for err in (-y, -t, t-b):
        yield 'D=T tie', small+[2*y <= t, 2*y-t+err >= 0]
    attempt = [d > 0, 2*x >= d, 10*rho < 7*d, 2*b >= d]
    for bad in (2*rho >= d+x, 2*rho >= 3*x):
        yield '7/10 denominator', attempt+[bad]
    yield '7/10 denominator', attempt+[7*x >= 4*d, 48*rho >= 59*x]
    for fee in (3*d/4, 2*d/3+d/12):
        yield '7/10 cost', attempt+[rho >= fee]
    for bad in (14*b <= 25*t, 25*t >= 7*d, 5*rho >= 14*t):
        yield '7/10 cost', attempt+[5*t <= 2*rho, 4*t >= d, bad]
    R, P, q, u, g, d, a, y = coordinates(8)
    endpoint = [R >= F(17, 15), R <= F(17, 15), q >= 4+2*R+g, 2*P >= q,
                2*y >= R+3]
    for fee in ([g >= 2*y/3], [4*u >= y, g >= 2*u+F(31, 120)]):
        yield 'endpoint', endpoint+fee+[6-P-R > F(87, 80)]
    for bad in (4*R-P >= y, 6-P-R >= y, R/2 < F(31, 60), y/4 < F(31, 60)):
        yield 'endpoint', endpoint+[bad]
    top = [R >= F(19, 17), R <= F(17, 15), 2*y >= R+3]
    for fee in (2*y/3, 27*y/40, 5*R/4):
        yield 'upper 13', top+[3*fee < R+3]
    low = [R > F(4, 5), R <= 1, g <= R+F(2, 5), g <= 4-3*R]
    for fee in (1+7*R/20, 1+F(49, 160), F(4, 3)):
        yield 'lower 13', low+[g >= fee]
    for a0, b0 in [(1+R/2, R), (R+F(1, 2), 1), (R+F(1, 2), (R+1)/2)]:
        for bad in (4*a0 > 7*b0, a0 < b0, a0 > F(3, 2), R > b0, 7*a0/80 >= R/6):
            yield 'two targets', low+[bad]
    yield 'two targets', low+[8*d <= a, 4*a <= 7*y, 4*u >= y, 7*u < 8*d]


def angle_checks():
    # Parity and mod 3 in e6-spacing.md.4. Verify the Pell norm identity
    # by interpolation (degrees in k,r,c at most 4,2,2).
    for coeffs, expected in [((1, 1, 1), {(1, 1, 1), (-1, -1, -1)}),
                             ((1, 1, 2), {(1, 1, -1), (-1, -1, 1)})]:
        result = {s for s in product((-1, 1), repeat=3)
                  if sum(i*j for i, j in zip(coeffs, s)) % 3 == 0}
        if result != expected:
            raise ArithmeticError(result)
    for k, r, c in product(range(5), range(3), range(3)):
        d = k*(k-1)
        v = (2*k-1)*r - 2*d*c
        w = (2*k-1)*c - 2*r
        if v*v-d*w*w != r*r-d*c*c:
            raise ArithmeticError((k, r, c))
    if {((2*k-1)*5 - 2*r) % 6 for k in (1, 4) for r in (0, 3)} != {5}:
        raise ArithmeticError('descent residue')


def verify(dump=False, emit=None):
    angle_checks()
    counts = Counter()
    for tag, rows in systems():
        proof = eliminate(rows)
        if not proof:
            raise ArithmeticError((tag, rows))
        counts[tag] += 1
        if emit:
            emit('e6-core', (tag, counts[tag]), rows, proof)
        if dump:
            print(tag, counts[tag])
            for i, (affine, strict) in enumerate(rows):
                print(i, ' '.join(map(str, affine)), '>0' if strict else '>=0')
            print('positive multipliers', proof)
    if not F(87, 80) < F(49, 45) or F(32, 25)+1-F(25, 14) != F(173, 350):
        raise ArithmeticError('critical margins')
    print('e6: finite core,', sum(counts.values()), 'exact scalar certificates')


if __name__ == '__main__':
    verify('--dump' in sys.argv)
