"""Finite checks for the sextic interval 4/5 < R <= 1. Run with --dump
to print each exact affine system and a positive integer certificate.
The analytic reductions and the algebraic arguments are in the notes.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import gcd
import sys

import fifth
from linear import coordinates, eliminate


def assert_exact(condition, message):
    if not condition:
        raise ArithmeticError(message)


def mark_shapes():
    # One symbol per compulsory external input. 01 and 10 in marks
    # denote direct external payments. The others denote ordinary rows
    # taking one or more such inputs. Z and W counts are exact.
    types = ('01', '02', '10', '11', '12', '20', '21', '31')
    rest = set()
    for count in range(3):
        for marks in combinations_with_replacement(types, count):
            z, w = [3-sum(int(label[i]) for label in marks) for i in range(2)]
            if not (0 <= z <= 2 and 0 <= w <= 1):
                continue
            if w and ('02' in marks or (z == 2 and '12' in marks)):
                continue
            if '31' in marks and count == 2:
                continue
            if sum(sum(map(int, label)) >= 3 for label in marks) > 1:
                continue
            if '12' in marks:
                assert_exact(count == 2, marks)
                continue
            if '21' in marks:
                companion, = (r for r in marks if r != '21')
                assert_exact(count == 2 and companion[1] != '0', marks)
                if companion != '11':
                    continue
            rest.add((z, w, marks))
    assert_exact(rest == {
        (1, 1, ('11', '11')), (2, 0, ('02', '11')),
        (2, 1, ('01', '11')), (0, 1, ('11', '21')),
    }, rest)
    # Det absolute values for the two mixed rows and one singleton.
    for labels, expected in [
        (('01', '11', '21'), {(1, 2, 1), (3, 2, 1)}),
        (('01', '11', '11'), {(2, 1, 1)}),
        (('10', '11', '02'), {(2, 2, 1)}),
        (('10', '01', '11'), {(1, 1, 1)}),
    ]:
        coeff = set()
        for signs in product((1, -1), repeat=3):
            pts = [(int(row[0]), s*int(row[1])) for s, row in zip(signs, labels)]
            vals = [abs(pts[i][0]*pts[j][1]-pts[j][0]*pts[i][1])
                    for i, j in ((1, 2), (2, 0), (0, 1))]
            if not min(vals):
                continue
            coeff.add(tuple(a//gcd(*vals) for a in vals))
        assert_exact(coeff == expected, (labels, coeff))


def fifth_bounds():
    t, z, b, d, s, h, u, v, e = coordinates(9)
    # e6-five, including the strict endpoint t = 16/5.
    base = [t <= F(24, 5), 5*t/4-b >= 4, d <= F(24, 5)-t]
    for test in [t < F(16, 5), F(1, 5)+b+d >= 3]:
        yield 'F5 entry', base+[test]
    for test in [1+2*b >= t-F(6, 5), 2*(t+b-3) >= t-F(6, 5), t < 3+b]:
        yield 'F5 differential', base+[t <= F(18, 5), test]
    high = base+[t > F(18, 5), s <= 5*d, s >= 5*d]
    yield 'F5 interpolation', high+[s >= 6]
    yield 'F5 interpolation', high+[s < 5, 5*b+2*s >= 14]
    yield 'F5 interpolation', high+[s >= 5, 5*b+2*s-14 > s-5]
    for i, j in product(range(7), repeat=2):
        if i+j <= 5 or (i+j == 6 and j >= 2):
            yield 'F5 interpolation', high+[s > 5, i+j*(s-5) >= s]
    # e6-five-unit
    first = [t > 3, z <= 1, 4*z >= t, 5*z-t+b < F(3, 2)]
    yield 'F5 unit', first+[b >= F(3, 4)]
    for test in [u <= v, u+2*e >= F(6, 5), F(1, 5)+2*e+2*v >= u]:
        yield 'F5 unit', first+[h+5*v <= b/2, 5*u >= t-h, 5*u <= t-h, 4*e <= h, test]
    third = [t <= 4*z, t+z <= 6, 2*t-b-3*z >= 4, t-b <= 3]
    for test in [z < 1, t < 4, b+(6-z)/5 > F(74, 25), (t-b)/5 < F(14, 25)]:
        yield 'F5 linear', third+[test]
    # e6-five-disks
    for test in [2*t-b-3*z >= 4, t-b > 3]:
        yield 'F5 joint', [t <= 4*z, t+z <= 6, 2*b >= t, test]
    yield 'F5 global', [z > F(4, 5), z <= 1, 2*t < 8-z, b <= 2*t-4-3*z,
                        5*z-t+b >= F(3, 2)]


def binary_bounds():
    t, z, b, u, d, l, R, Q = coordinates(8)
    # Weak inequality in the antecedent because C = 4 is included.
    base = [t <= F(24, 5), 5*t/4-b >= 4]
    for test in [t < F(16, 5), 1+2*b >= 2*t-F(18, 5)]:
        yield 'F2 endpoint', base+[test]
    yield 'F2 endpoint', base+[t > F(7, 2), 2*t-b <= F(53, 8)]
    yield 'F2 endpoint', [l > F(49, 16), d <= F(9, 2)-l+u,
                          u < F(1, 16), d >= F(3, 2)]
    choose = [t <= 4*z, t+z <= 6, 2*t-b-3*z >= 4]
    for extra in [[2*b >= t], [t-b <= 3, 2*t < 4*z+1],
                  [t-b <= 3, 2*t < 8-z], [t-b <= 4-2*z/3, 2*t <= 7*z],
                  [t-b <= F(10, 3)*(1-z/6)], [t-b <= 3-z/2],
                  [t-b <= 4-2*z/3-4*l/9, l >= z]]:
        yield 'F2 weight three', choose+extra
    # Small-cost final Z disk.
    low = [R > F(4, 5), R <= 1, t <= 4*R, Q >= 4+107*R/40, 2*t-b >= Q]
    for test in [Q <= F(49, 8), t <= F(307, 100), 1+2*b >= 2*t-F(18, 5)]:
        yield 'F2 small cost', low+[test]
    for extra in [[t+2*z <= 5], [t+3*z <= 6]]:
        yield 'VV', [t <= 4*z, t > F(7, 2)]+extra
        yield 'VV', [6*t <= 13*z, t > F(307, 100)]+extra
    pay = [t <= 4*z, t+2*z <= F(11, 2)]
    for test in [t > F(11, 3), 2+t/4-(6-5*t/4)/4+F(3, 2) <= t]:
        yield 'QV', pay+[test]
    yield 'QV', pay+[12*t <= 29*z, t > F(319, 106)]


def laurent_and_31():
    P, R, Q, j, b, t, z, d, m, k, l, a = coordinates(12)
    base = [R > F(4, 5), R <= 1, Q >= 4+107*R/40, P <= 4*R, 2*P >= Q,
            j >= 4*R-P, j <= 4*R-P, b >= 2*P-Q, b <= 2*P-Q]
    for bad in [P <= 3*R, j+b > F(53, 40), 2*(j+b) >= 3,
                P-3 > F(93, 80), (1+b)/2 > F(93, 80), (P-b/2)/2 <= F(3, 2),
                6*R+1 >= 8, b >= 2*R]:
        yield 'Laurent descent', base+[bad]
    yield '31 residual', base+[6-P-R >= 2*R, R > F(320, 347)]
    for bad in [8-R-2*P >= R, R >= 1, 2+2*R <= P]:
        yield 'Laurent large Q', base+[2*P < 8-R, Q >= 4+3*R, bad]
    disk = [t <= 4*z, t+z+d <= 6, 2*d >= 3*z+1, t >= Q/2, Q > F(307, 50)]
    for test in [t > F(44, 13), 3*t/2 >= Q, t <= 2*z, d <= 1, 2*t-Q >= F(3, 4),
                 (6-d)/5+2*t-Q >= F(3, 2)]:
        yield 'F5 row 31', disk+[test]
    yield 'F5 row 31', [m > 0, l >= m/4, 2*a >= 3*l+k, 6*k >= m+l+a, m >= 3*k+a]
    yield 'F5 row 31', base+[P+5*R/2 <= F(11, 2), 5*R+P-Q >= F(3, 2)]


def allocation_bounds():
    R, g, Q, t, x, y, c, D = coordinates(8)
    region = [R > F(4, 5), R <= 1, Q >= 4+2*R+g]
    low = region+[g >= 27*R/40, g < R, 2*t >= Q]
    for test in [4*R-t > F(53, 80), 6-t-R >= 2*R+1, t <= 3*R,
                 6-t-R >= 3*R, 6-t-R-R-F(1, 2) >= (1+R)/2,
                 (1+R)/2+2*R <= 1+R+g/2, R+g/2 >= R+F(1, 2),
                 R+g/2 >= 1+R/2]:
        yield 'small cost', low+[test]
    for output in [3*R+1, R+3, 2*R+2]:
        yield 'small cost', low+[Q >= 3+output, Q < 4+3*R]
    unit = region+[2*t < 8-R, 2*t >= Q, g >= 27*R/40]
    for test in [2*t-Q >= 2*R, 2+2*R <= t, 2*t-3 >= 2*(2*R+1),
                 F(9, 2)-2*R >= 2+2*R]:
        yield 'binary unit', unit+[test]
    high = region+[Q >= 4+3*R, Q <= F(22, 5)+3*R, 2*t < 8-R, Q <= 2*t,
                   c-D < Q+2*g-3*R-6]
    for test in [g > F(13, 10), 3*R <= 2*g, 4*R-t >= R/2, c-D >= 1,
                 2*t-Q >= 2*R, 2*t-3-(3+3*R-2*g-R/2) >= 2*R,
                 F(19, 5)-R/2 >= 2+2*R]:
        yield 'large Q', high+[test]
    yield 'large Q', high+[Q <= 4+F(4, 33)+3*R, c-D >= F(10, 33)]
    for a, b in [(1+R/2, R), (R+F(1, 2), 1), (R+F(1, 2), (1+R)/2)]:
        pair = high+[x >= a, y >= b, g >= (x+y)/2+7*a/80]
        for test in [7*a/80 > R/6, a > 2*R, a < b, b < R]:
            yield 'two marks', region+[test]
        yield 'two marks', pair+[2*(x+y-a-b)>F(1, 100)]
    yield 'two marks', high+[g >= (1+R/2+R)/2+7*(1+R/2)/80]
    yield 'two marks', high+[g >= (R+F(3, 2))/2+7*(R+F(1, 2))/80]
    yield 'small angle', high+[2*x <= g, 2*x <= 3*(2*x-1)+F(1, 50)]


def verify(dump=False, emit=None):
    fifth.check()
    mark_shapes()
    counts = Counter()
    for checks in (fifth_bounds(), binary_bounds(), laurent_and_31(), allocation_bounds()):
        for tag, constraints in checks:
            proof = eliminate(constraints)
            if not proof:
                raise ArithmeticError((tag, constraints))
            counts[tag] += 1
            if emit:
                emit("e6-lower", (tag, counts[tag]), constraints, proof)
            if dump:
                print(tag, counts[tag])
                for i, (affine, strict) in enumerate(constraints):
                    print(i, ' '.join(map(str, affine)), '>0' if strict else '>=0')
                print('positive multipliers', proof)
    print('e6 lower interval:', sum(counts.values()), 'exact linear certificates,',
          '4 pairs of marks and their signed coefficients')


if __name__ == '__main__':
    verify('--dump' in sys.argv)
