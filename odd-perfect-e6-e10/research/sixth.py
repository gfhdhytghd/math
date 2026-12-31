"""Verify the finite arithmetic in e6.md, e6-binary.md and companion notes.

Only Python's standard library and the included exact arithmetic routines
are used. Pass --dump for the Farkas multipliers and their input rows.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import comb
import sys

from binary import diff, divide, gcd, geom, mul, power, same
from linear import coordinates, eliminate


def binary():
    Y = 2
    f, f5, f7 = (geom(Y, n) for n in (3, 5, 7))
    for poly in (f, f5, f7):
        same(gcd(poly, diff(poly)), 1)
    same(f5, 1 ^ mul(Y, power(Y ^ 1, 3)))
    same(mul(Y ^ 1, f7), 1 ^ power(Y, 7))
    same(gcd(f7, f), 1)
    same(gcd(f7, 1 ^ power(Y, 12)), 1)
    same(divide(mul(Y ^ 1, f7), power(Y, 6))[1], 1)
    same(divide(power(mul(Y ^ 1, f7), 2), power(Y, 6))[1], 1)
    same(divide(power(mul(Y ^ 1, f7), 3), power(Y, 12))[1], 1 ^ power(Y, 7))
    same(divide(power(mul(Y ^ 1, f7), 6), power(Y, 12))[1], 1)
    same(1 ^ power(Y, 12), mul(power(Y ^ 1, 4), power(f, 4)))
    same(gcd(power(f, 4) ^ f7, power(Y ^ 1, 2)), 1 ^ Y)
    same(divide(f7, power(Y, 3))[1], f)
    same(divide(power(f7, 3), power(Y, 6))[1], mul(1 ^ Y, 1 ^ power(Y, 4)))
    # The floor bound for e >= 5 follows by removing the floor.
    for s, e in product((4, 8), range(1, 5)):
        if 16*(s*e//20) > s*(e-1):
            raise ArithmeticError(('floor', s, e))


def remainders():
    t, b, u, d, y, h, v = coordinates(7)
    # For the degree bounds the extremal theta is at one of the endpoints.
    for theta in (1, 3):
        base = [t <= F(24, 5), (2-F(theta, 4))*t-b >= 7-theta]
        for test in [t < F(16, 5), 2*t-b < F(32, 5), 1+2*b >= 2*t-F(18, 5)]:
            yield 'remainder', base+[test]
        first = base+[u < F(1, 2), d <= 3-t+u]
        for test in [2*u >= 3, F(1, 2)+u+d >= 3, b+2*d+1 >= 3,
                     d >= F(3, 2), 1+u >= F(3, 2)]:
            yield 'opening s=2', first+[test]
        second = base+[u < F(1, 16), d <= F(9, 2)-t+u]
        yield 'opening s=4', second+[d >= F(3, 2)]
        for test in [2*t-b <= F(53, 8), b+d+F(3, 4)-3 >= F(1, 4),
                     4-t+2*u >= 1, b+2*d+F(3, 2)-3 >= 1]:
            yield 'opening s=4,8', second+[t > F(7, 2), test]
        yield 'small q', [d <= F(49, 8), d <= 2*t, d-theta*t/4 >= 7-theta]
    # When theta ranges over the interval, (2-theta/4)t-b >= 7-theta
    # at some theta implies it at an endpoint since the difference is affine.
    yield 'pure Z', [y <= h+3, h < 1, y >= 4]
    yield 'pure Z', [2*d >= 1, d+6*v < 1, d-v <= 2*d-1]


def disks():
    t, z, b, l = coordinates(4)
    basic = [t <= 4*z, t+z <= 6]
    for theta in (1, F(7, 3), 3):
        choose = basic+[2*t-b-theta*z >= 7-theta]
        yield 'subdisk', choose+[2*b >= t, 5*t < 24]
        yield 'subdisk', choose+[b >= 3]
        for root in [2*t < 4*z+1, 2*t < 8-z]:
            yield 'subdisk', choose+[t-b <= 3, t < F(25, 6), root]
    w = basic+[t-b <= 4-2*z/3]
    yield '13 double disk', w+[2*t-b-z >= 6, t <= 2*z]
    yield '13 single disk', w+[2*t-b-3*z > 4, 2*t <= 7*z]
    yield 'universal', w+[2*t-b-3*z > F(22, 5)]
    v = basic+[2*l >= z, t+z+l <= 6, t-b <= 4-2*z/3-4*l/9]
    yield 'V to W', basic+[t-b <= 3-z/2, 2*t-b-z > 6]
    yield 'V to Z', v+[2*t <= 7*z, 2*t-b-z > F(89, 15)]
    yield 'V to Z', v+[2*t-b-3*z > 4+F(4, 33)]
    for extra in [l >= z, z <= F(1, 3), z > F(12, 11)]:
        yield 'V to Z', v+[t >= 4*z, 2*t-b-z > 6, extra]
    for theta, maxz in [(1, F(12, 11)), (F(7, 3), F(6, 5))]:
        yield 'pure W', basic+[t-b <= F(10, 3)*(1-z/6), z <= maxz,
                                2*t-b-theta*z > 7-theta]
    yield 'J', w+[2*t <= 7*z, 2*t-b-7*z/3 > F(14, 3)]
    yield 'J', w+[2*t-b-7*z/3 > F(14, 3), z <= F(2, 3)]
    for extra in [2*z >= 3, t <= 3*z, t > F(14, 3)]:
        yield 'mixed QQ', w+[2*t-b-z > 6, 2*t <= 7*z, extra]


def thirteen():
    R, Q, P, cost, y, t = coordinates(6)
    base = [5*R > 4, 15*R <= 17, Q >= 4+2*R+cost,
            Q <= 2*P, P <= 4, P <= 4*R, 2*y >= R+3]
    for bad in [cost > 2, 4*R-P >= y, 6*cost >= 7*y, 8-R <= 4*R+1]:
        yield '13 source', base+[bad]
    case = base+[y >= 2, Q >= 3+2*y, 3*P-Q >= 2+y]
    for bad in [Q-R < 6, 2*P+R <= 8]:
        yield '13 QQ', case+[bad]
    # A fourth-power supplier on the common curve gives 15 t >= 2+3 y.
    yield '13 fourth', base+[y >= 2, 3*cost <= 4, 15*t >= 2+3*y,
                             cost >= 2*t+F(7, 25)]
    for bad in [9*R <= 8, Q+R <= 8, Q-3*R <= 4]:
        yield '13 QE', base+[3*cost > 4, bad]


def interpolation():
    # In x,h the two degrees of the identity are at most 13 and 3.
    # A grid over the integers checks every coefficient. The derivative
    # factor u^2 has been removed. See also Lean's Triple.interpolation.
    for x, h in product(range(-6, 8), range(-1, 3)):
        f = x**4+x**3+x**2+x+1
        g = 4*x**3+3*x**2+2*x+1
        s, v = -(h+1)*f, -(h+1)*g
        a = (27*s+15)*x**3-8*s*x**2+(5*s+5)*x+s+5
        b = -(221*s**2+150*s+25)*x**2+(108*s**2+105*s+25)*x-17*s**2-5*s
        c = (452*s**3+360*s**2)*x-309*s**3-450*s**2-450*s-125
        same(a*v**2+b*v+c, 25*(h*h+h+1)*((h+1)*(4*x+13)*f-5))


def height_tests():
    R, Q, P, cost, c, D, L, E, y = coordinates(9)
    base = [R > 1, R <= F(17, 15), Q >= 2*R+5, 2*P >= Q,
            Q >= 4+2*R+cost, E+L > 0, L <= Q+2*cost-E-3*R-6-c+D]
    # Direct strict derivative proof, without using sixX's global Q lower bound.
    direct = [R >= F(17, 15), 2*y >= R+3, Q >= 3+2*y,
              3*P-Q > 2+y, 6-P-R >= R]
    yield '13 direct', direct
    # n denotes the total polar degree in either the polynomial or the
    # Laurent setting. Here D = 1/n. A real critical point in the latter
    # setting and loss from ordinary differentiation in the former are
    # the geometric inputs, not consequences of these scalar comparisons.
    endpoint = [15*R >= 17, 15*R <= 17, 2*y >= R+3,
                Q >= 4+2*R+cost, 2*P >= Q]
    yield '13 W in A', endpoint+[2*P >= Q+1, 2*cost >= 1,
                                80*(6-P-R) > 87]
    common = endpoint+[Q >= 3+2*y, 3*P-Q >= 2+y+D]
    yield '13 total poles', common+[6-P-R > R-D/3]
    yield '13 total poles', common+[Q >= 2*R+5, 6-P-R > F(49, 45)-D/3]
    yield '13 abc', endpoint+[Q >= 2*R+5, 3*P-Q >= 2+y, 45*(6-P-R) > 49]
    # This witness pins down the exact equality obstruction under the
    # weak assumptions. It is a numerical point, not a prime allocation.
    R0, P0, Q0, H0 = F(17, 15), F(56, 15), F(107, 15), F(31, 15)
    same(6-P0-R0, R0)
    same(3*P0-Q0, 2+H0)
    same(3+2*H0, Q0)
    same(2*P0-Q0, F(1, 3))
    for mode in [3*P-Q > 2+y, cost >= 2*y/3, cost >= 27*y/40]:
        yield '13 stronger', base+[2*y >= R+3, mode, 6*(6-P-R) >= 19-11*R]
    for mode in [3*P-Q >= 2+y, cost >= 2*y/3, cost >= 27*y/40]:
        yield '13 endpoint', base+[2*y >= R+3, mode, 6*(6-P-R) > 19-11*R]
    for test in [4*R-P > F(9, 10), 6-P-R >= F(3, 2), 2*P <= 8-R,
                 2*P <= 4*R+1, Q-R <= 6]:
        yield 'basic', base+[test]
    broad = base+[Q <= F(22, 5)+3*R]
    for test in [2*cost >= 2+R, cost >= 2, c >= D+2*R-F(4, 5),
                 c >= D+2, c >= D+1+R]:
        yield 'first budget', broad+[test]
    with_v = broad+[Q <= 4+F(4, 33)+3*R]
    for test in [cost >= F(4, 3), 2*cost >= 1+R+F(1, 2), c >= D+1]:
        yield 'V budget', with_v+[test]
    with_j = broad+[3*Q <= 14+7*R]
    for test in [2*cost >= 1+R, 6*cost >= 7, c >= D, 3*cost > 2+R]:
        yield 'J budget', with_j+[test]
    for test in [cost >= 3*y/4, cost >= 27*y/40, cost >= F(5, 4), 3*cost > 2*y]:
        yield 'J with mixed E', with_j+[2*y >= R+2, test]
    same(F(17, 15)-F(19-11*F(17, 15), 6), F(2, 45))


def verify(dump=False, emit=None):
    binary()
    shifts()
    rows()
    counts = Counter()
    interpolation()
    for tests in [remainders(), disks(), thirteen(), height_tests()]:
        for label, constraints in tests:
            proof = eliminate(constraints)
            if not proof:
                raise ArithmeticError((label, constraints))
            counts[label] += 1
            if emit:
                emit("e6-upper", (label, counts[label]), constraints, proof)
            if dump:
                print(label, counts[label])
                for i, (affine, strict) in enumerate(constraints):
                    print(i, ' '.join(map(str, affine)), '>0' if strict else '>=0')
                print('positive multipliers', proof)
    print(f'e6: {sum(counts.values())} exact linear certificates, GF(2) identities, '
          'triple-root identity over Z, shifts n=3..32 and 5 final row patterns')
    print('e6: endpoint v < 49/45, gap > 2/45 (weak derivative: >= 2/45)')

def shifts():
    # Regression check for the binomial identity. The proof works for every n.
    for n in range(3, 33):
        for u, v, M in [(5, -37, 7), (5, 61, 7), (5+14*3, 61+98*4, 7)]:
            if (u-v) % M or (v*v+3) % (M*M) or u % 3 == 0:
                raise ArithmeticError('shift fixture')
            low = high = 0
            for a in range(n+1):
                j, parity = divmod(n-a, 2)
                for b in range(j+1):
                    term = (comb(n, a)*comb(j, b)*(u-v)**a*v**parity
                            *(v*v+3)**b*(-3)**(j-b))
                    if a+2*b < n-1:
                        if b >= j or a+2*b+parity > n-2 or term % 3:
                            raise ArithmeticError(('low term', n, a, b))
                        low += term
                    else:
                        high += term
            if low+high != u**n or high % (M**(n-1)) or high % 3 == 0:
                raise ArithmeticError(('binomial separation', n))
        if F(n-2, n-1) + F(n-1, n-2) <= 2:
            raise ArithmeticError(('pure pair', n))


def rows():
    # After (8) and (9). Every J input is to 01 or 10.
    leaves = set()
    for K, KZ in [(0, 0), (1, 0), (0, 1)]:
        for n in range(1, 7):
            for l in combinations_with_replacement(['01', '02', '10', '11', '20'], n):
                if sum(int(r[0]) for r in l) != 3-KZ or sum(int(r[1]) for r in l) != 3-K:
                    continue
                if any(sum(r[i] == '0' for r in l) > 1 for i in range(2)):
                    continue
                if '01' not in l and '10' not in l:
                    continue
                leaves.add(l)
    if leaves != {('01', '10', '11', '11'), ('01', '11', '11'), ('10', '11', '11'),
                  ('02', '10', '11'), ('01', '11', '20')}:
        raise ArithmeticError(leaves)
    triples = {l for l in leaves if len(l) == 3}
    # With four rows choose the two mixed rows and whichever single receives J.
    if {(r, '11', '11') for r in ['01', '10']} - triples:
        raise ArithmeticError('four-row reduction')
    for l in triples:
        for signs in product([1, -1], repeat=3):
            a, b, c = [(int(r[0]), int(r[1])*e) for r, e in zip(l, signs)]
            if not any(
                i*a[0]+j*b[0]+k*c[0] == i*a[1]+j*b[1]+k*c[1] == 0
                for i, j, k in product(range(-2, 3), repeat=3)
                if (i, j, k) != (0, 0, 0)
            ):
                raise ArithmeticError((l, signs))


if __name__ == '__main__':
    verify('--dump' in sys.argv)
