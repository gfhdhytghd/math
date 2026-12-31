"""Exact inequalities and signed valuation pairs for e10-supplier."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd

from linear import coordinates, eliminate


def claims():
    P, Q, R, g, r, E, t, s, K, k, x, u, z, m, b, d = coordinates(16)
    base = [P <= 10, Q <= 2*P, 2*R+8+g <= Q, 4*Q <= 20*R+P]
    for side in [P >= 3*R, 3*Q <= 11*R+2*P]:
        for bad in [11*g > 52, 33*g > 22*R+76, 22*g > 11*R+64]:
            yield 'cost caps', base+[side,bad]

    # t >= l-1 for an external supplier of l >= 2 shares, by integer abc.
    cap = [11*g <= 52, 33*g <= 22*R+76, 22*g <= 11*R+64, 5*R > 11,
           g <= 2*r+E, g >= 2*r+E, t >= 1, s >= R+k/2]
    for index, shares in [(4, 4), (6, 3), (8, 2)]:
        yield 'index reduction', cap+[t >= shares-1, g >= (index-2)*t]
    six = cap+[E >= 2*t, r >= t, K >= 2]
    for bad in [11*(r-t) > 4, 11*r > 15, g >= 4*t+s/2]:
        yield 'six', six+[bad]
    yield 'six', six+[6*t >= s+2, K+k >= 5, g >= 4*t+(K-2)/2]

    four = cap+[t >= 2, r >= t]
    for bad in [11*(g-2*t) > 8, 11*(r-t) > 4, 11*r > 26, g >= 2*t+F(4, 5)]:
        yield 'four', four+[bad]
    ordinary = four+[b >= 3, x <= 1+r, x >= b-1]
    for bad in [x <= 1+r-t, x >= b-1+t, b >= 5]:
        yield 'large row', ordinary+[bad]
    both = ordinary+[2*x >= b+t]
    yield 'large row', both+[x <= r]
    for bad in [u <= 1+r-t, 2*u >= d+t]:
        yield 'second row', both+[d >= 3, u >= d-1, u <= r, bad]
    # The core has denominator of height at most 2(g-2t).
    low = both+[u <= 2*(g-2*t)]
    for bad in [2*u >= 1+t, u >= t, u >= F(3, 2)]:
        yield 'small row', low+[bad]
    yield 'angle strictness', low+[b >= 4, 2*u >= x]
    # Extra fees after adjoining the actual remaining W suppliers.
    for lo, pay in [(F(1, 4), F(27, 10)), (F(1, 2), 2),
                    (F(1, 6), F(9, 2)), (F(1, 8), 6)]:
        yield 'one extra share', [x >= lo, pay*x < F(27, 40)]
    for cost in [2, F(3, 2), F(4, 3), F(13, 10),
                 F(5, 4)+F(1, 32), F(7, 6)+F(7, 80)]:
        yield 'two extra shares', [m >= cost, m < F(301, 240)]
    for other in (0, F(27, 40), F(301, 240)):
        yield 'ordinary cap', cap+[4*t >= s+2+m, g >= 2*t+other,
                                     m > F(42, 11)-k/2-2*other]
    double = cap+[4*t >= s+2+m, g >= 2*t+F(301, 240)]
    for bad in [m > F(1729, 1320)-k/2, 2*m >= 3]:
        yield 'ordinary cap', double+[bad]
    yield 'ordinary cap', double+[k >= 1, m > F(1069, 1320)]
    yield 'ordinary cap', double+[k >= 1, m >= 1]
    upstream = double+[5*g <= 22, 2*g <= 6*R-11]
    for bad in [2*g-R > F(11, 2), m > F(119, 120)-k/2, m >= 1]:
        yield 'additional upstream cap', upstream+[bad]
    yield 'additional upstream cap', upstream+[k >= 1, m > F(59, 120)]
    yield 'additional upstream cap', upstream+[k >= 1, 2*m >= 1]


def valuation_pairs():
    """All signs for X,Y and a hypothetical square row giving T only."""
    count = 0
    for b, d in [(3, 2), (4, 2), (4, 1)]:
        for i, j, k, l in product((-1, 1), repeat=4):
            cols = [(i*b, j), (k*d, 0), (0, l)]
            v, w, z = cols
            det = lambda a, e: a[0]*e[1]-a[1]*e[0]
            coeff = (det(w, z), det(z, v), det(v, w))
            coeff = tuple(a//gcd(*coeff) for a in coeff)
            if any(sum(a*c[s] for a, c in zip(coeff, cols)) for s in (0, 1)):
                raise ArithmeticError((cols, coeff))
            if b == 3:
                if tuple(map(abs, coeff)) != (2, 3, 2):
                    raise ArithmeticError((cols, coeff))
            elif tuple(map(abs, coeff)) != (1, 4//d, 1) or sum(coeff[1:]) % 2 == 0:
                raise ArithmeticError((cols, coeff))
            count += 1
    return count


def verify(emit=None):
    counts = Counter()
    for case, rows in claims():
        proof = eliminate(rows)
        if not proof:
            raise ArithmeticError((case, counts[case]))
        counts[case] += 1
        if emit:
            emit('e10-supplier', (case, counts[case]), rows, proof)
    # A polynomial identity of degree eight in the stand-alone note.
    for u in range(9):
        c = u*u+2*u
        result = c**4+3*c**3+9*c**2+17*c+11
        if result != (u**4+u**3+u**2+u+1)*(u**4+7*u**3+19*u**2+23*u+11):
            raise ArithmeticError(('short note', u))
    if F(11, 2)-2-F(7, 3) != F(7, 6) or F(31, 24)-F(58, 45) != F(1, 360):
        raise ArithmeticError('short note bounds')
    print(f'e10: supplier, {sum(counts.values())} certificates, {valuation_pairs()} signed patterns')


if __name__ == '__main__':
    verify()
