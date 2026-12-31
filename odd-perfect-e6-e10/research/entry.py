"""Finite calculations in curve.md, two.md, three.md and the source notes.

The geometric arguments, abc, divisibility and non-Archimedean comparisons
are not checked here. All fractions and signs in the scalar systems are exact.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import comb
from linear import coordinates, eliminate


def systems():
    R, P, Q, eta, g, r, E, s, K, k, H = coordinates(11)
    w = 2*P-Q
    for e in (6, 10):
        lo = F(4, 5) if e == 6 else F(11, 5)
        start = [R > lo, Q >= 2*R+e-2+g, P <= e, P <= 4*R,
                 eta <= F(1, 4), w >= 0]
        yield 'base: common prime', start+[P <= R+1]
        yield 'base: first derivative', start+[w+eta >= P]
        if e == 6:
            yield 'base: second derivative', start+[R <= 1, w+3*eta >= 3]
            yield 'base: second derivative', start+[
                R > 1, 15*R <= 17, 4*g >= 1, 8*eta <= 1, w+3*eta >= 3]
        else:
            yield 'base: second derivative', start+[
                2*P <= 6*R+1-eta, w+3*eta >= 2*R]
    # Sextic: mutual exchange and the elementary cost of a missing Z or W.
    six = [5*R > 4, 15*R <= 17, P <= 4*R, 2*P <= 8, w >= 0,
           Q >= 4+2*R+g]
    cross = six+[2*P <= 7, P <= 4*R-1, g > 0]
    for bad in (R <= 1, 4*g > 3, 40*g >= 27*R, 4*R-P-1 > F(2, 5),
                w >= 1):
        yield 'extra crossing', cross+[bad]
    for bad in (80*R < 89, 6-P-R >= R+F(1, 2),
                3*P-Q >= 2+R+F(1, 2)):
        yield 'extra crossing: 21', cross+[40*g >= 27, bad]
    for d, part in ((R, R <= 1), (R*0+1, R >= 1)):
        a = six+[part, 2*g >= d, w >= 1]
        for bad in (2*Q-2*P < 5, 4*R-P >= 1, 11*R < 10, 11*P < 40,
                    2*P+R <= 8, 1+2*w > 2*P-4):
            yield 'W divides A', a+[bad]
    high = six+[R > 1, 40*g >= 27, Q < 5+2*R]
    for bad in (2*(4*R-P) >= R+1, 6-P-R >= 2*R,
                Q >= 6+3*R/2, Q >= 4+3*R, 40*Q <= 267,
                Q-F(11, 3) <= F(23, 10)):
        yield 'upper input', high+[bad]
    # The weak binary estimate for both Laurent and ordinary reductions.
    ten = [5*R > 11, 2*P <= 6*R+1, Q >= 2*R+8+2*r+E, P <= 10, w >= 0,
           s <= R+1+r]
    for hyp in (3*Q <= 10*R+2*P, 2*Q <= 8*R+P):
        yield 'decic s bound', ten+[hyp, s >= 2*R]
    j = 4*R-P
    for bad in (P <= 2*R, P >= 4*R, 2*(j-R) >= j,
                2*(6*R-Q) >= j, 2*Q <= 8*R+P):
        yield 'double: Laurent remainder', ten+[s >= 2*R, bad]
    # A = Z*A_1. Only arithmetic assumptions are used here.
    a1 = w-R
    source = [5*R > 11, Q >= 2*R+8+2*r+E, P <= 10, a1 >= 0,
              j+a1 >= R, s >= R, s-R >= k-1, s <= R+1+r]
    yield 'decic: external budget', source+[2*r+E > 2]
    for bad in (K+k >= 3, r-H >= 1):
        yield 'decic: QE', source+[K+s <= 4*r+E, 2*H+E >= s/2, bad]
    yield 'decic: QQ', source+[K <= 3, r < 1, k >= 3]
    yield 'decic: QQ', source+[r >= 1, E > 0]
    yield 'decic: QQ', source+[s >= 2*R]
    yield 'decic: QQ', source+[s > R+k-1, k >= 3]


def patterns():
    # After removing 30 and 32, at most one pure row in each column.
    allowed = [(i, b) for i in range(4) for b in range(3)
               if (i or b) and (i, b) not in [(3, 0), (3, 2)]]
    expect = {0: {'01.31', '10.22', '11.21', '12.20',
                  '01.10.21', '01.11.20', '10.11.11'},
              1: {'31', '10.21', '11.20'}}
    for K in range(2):
        cases = set()
        for count in range(1, 4):
            for rows in combinations_with_replacement(allowed, count):
                c, d = zip(*rows)
                if (sum(c), sum(d)) != (3, 2-K) or max(c.count(0), d.count(0)) > 1:
                    continue
                cases.add('.'.join(f'{i}{j}' for i, j in rows))
                if count < 3:
                    continue
                for signs in product((-1, 1), repeat=3):
                    v = [a*b for a, b in zip(c, signs)]
                    det = sorted(abs(v[i]*d[j]-v[j]*d[i]) for i, j in
                                 [(0, 1), (1, 2), (2, 0)])
                    if det[0] and det not in ([1, 1, 2], [1, 2, 2]):
                        raise ArithmeticError(('triple', rows, signs, det))
        if cases != expect[K]:
            raise ArithmeticError(('extra crossing', K, cases))
    # QQ when r <= 1 and y < 1.
    feasible = set()
    for count in range(1, 5):
        for a in combinations_with_replacement(range(1, 4), count):
            if sum(a) < 6 or a.count(3) > 1 or a.count(1) < count-2:
                continue
            feasible.add(''.join(map(str, reversed(a))))
    if feasible != {'3211', '321', '3111', '2211'}:
        raise ArithmeticError(feasible)


def identities():
    # Arithmetic remainder in e10-source, exact before reducing mod Z^2.
    # f5^2+f5*J+(1+Z*A1)J^2 = f(J)+Z*(2+J+A1*J^2) mod Z^2.
    for j, y in product(range(3), range(2)):
        coeffs = [min(i+1, 9-i) for i in range(9)]
        p = [coeffs[i]+(j if i < 5 else 0) for i in range(9)]
        p[0] += j*j
        p[1] += y*j*j
        fj = 1+j+j*j
        if p[:2] != [fj, 2-y+(1-y)*j+y*fj]:
            raise ArithmeticError('A = Z*A1')
    # Laurent unit in three.md: F5(1+D)/D = D^(-1)+D^2+D^3.
    if [sum(comb(i, j) for i in range(j, 5)) % 2 for j in range(5)] != [1, 0, 0, 1, 1]:
        raise ArithmeticError('unit monomial')
    # At U=1 the map U -> U^n has order 2^v2(n) in characteristic 2.
    # Check the exact Gauss radii, also at ties of binomial terms.
    for n in range(1, 65):
        m = n & -n
        order = next(i for i in range(1, n+1) if comb(n, i) % 2)
        if order != m:
            raise ArithmeticError(n)
        coeff = [comb(n, i) for i in range(1, n+1)]
        valuations = [(x & -x).bit_length()-1 for x in coeff]
        for t in [F(1, 3), F(1), F(3, 2), F(2), F(3), F(7)]:
            u = t
            for _ in range(m.bit_length()-1):
                u = u/2 if u <= 2 else u-1
            if min(v+i*u for i, v in enumerate(valuations, 1)) != t:
                raise ArithmeticError(('disk radius', n, t))


def verify(emit=None):
    patterns()
    identities()
    counts = Counter()
    for tag, rows in systems():
        proof = eliminate(rows)
        if not proof:
            raise ArithmeticError(tag)
        counts[tag] += 1
        if emit:
            emit('entry', (tag, counts[tag]), rows, proof)
    print(f'Entry lemmas: {sum(counts.values())} certificates, row and identity checks, '
          '384 exact pullback radii')


if __name__ == '__main__':
    verify()
