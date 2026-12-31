"""The characteristic-zero QQ identity and the remaining integer cases.

Each (K,k,m4) uses its own affine system. m4 counts W factors supplied
by fourth powers. The finite parameter range here is larger than the CSV.
The disk, angle, valuation and height arguments remain mathematical inputs.
"""
from fractions import Fraction as F
from itertools import product
from math import comb
from linear import coordinates, eliminate


def identities():
    # Polynomial identity X(X-1) F'_{11} = (10X-11) F_{11} + 11.
    for x in range(12):  # degree <= 11
        value = sum(x**i for i in range(11))
        deriv = sum(i*x**(i-1) for i in range(1, 11))
        if x*(x-1)*deriv != (10*x-11)*value+11:
            raise ArithmeticError(('F11', x))
    # Here Cp' = Dp + E0, and J stands for CB'. Every variable has
    # degree <= 2 after substitution. Interpolation is over the integers.
    for p, D, E0, B, J in product(range(3), repeat=5):
        G = p*p+p+B
        CGp = (2*p+1)*(D*p+E0)+J
        L, M = 2*E0-D, E0-2*D*B+J
        if CGp-2*D*G != L*p+M:
            raise ArithmeticError('first remainder')
    for p, B, L, M in product(range(3), repeat=4):
        if M*M-L*M+B*L*L != (L*p+M)*(M-L*p-L)+L*L*(p*p+p+B):
            raise ArithmeticError('norm remainder')


def cases():
    R, Q, r, E, w, delta, D1 = coordinates(7)
    g = 2*r+E
    # The hypothetical A constant, in both sources.
    base = [Q <= 4*R, Q <= 20, delta > 0, Q >= 2*R+8+g]
    yield 'constant A: QQ', base+[Q >= 4*R+2*delta]
    yield 'constant A: QE', base+[2*g >= R+delta]
    # The two strict inequalities in e10-balance imply the weak screens
    # and also retain the extra delta in e10-qq Section 8.
    start = [Q <= 5*R, Q >= 2*R+8+g, delta > 0,
             24-Q+w-2*R-delta > 0, 24-Q-2*R-delta+r > 0]
    yield 'retained delta', start+[11*r+7*E+3*delta >= 16]
    yield 'ordinary row balance', balance_test()
    for K in range(11):
        for k in range(11-K):
            U = 10-K-k
            for m4 in range(K+1):
                rows = start + [
                    2*delta >= k, delta > k-1, delta <= 1+r,
                    E >= F(K-m4, 3), g >= F(2*(K-m4), 3)+max(0, m4-F(1, 2)),
                    2*D1 <= U+4*r+E-w-2*delta+k, D1 >= U-2]
                if U >= 5:
                    rows.append(r >= 1)
                if U >= 7 and K > 0:
                    # All contributors have t <= r-1. Each b-share
                    # contributor of exponent >= 6 costs E >= b-4t.
                    rows.append(E >= (K-m4)*(1-4*(r-1)))
                    if m4:
                        rows.append(r >= F(5, 4))
                    if m4 >= 2:
                        rows.append(r >= F(3, 2))
                if U == 6 and m4 >= 2:
                    # Maximal fourth-power base t >= 1/2 and r-t >= 3/4.
                    rows.append(r >= F(5, 4))
                    if m4 >= 3:
                        # Three distinct primitive roots force r >= 3/2.
                        # A repeated base gives t >= 1, hence r >= 7/4.
                        rows.append(r >= F(3, 2))
                yield (K, k, m4), rows


def balance_test():
    R, Q, r, E, w, delta, D1, U, k = coordinates(9)
    return [Q >= 2*R+8+2*r+E, Q <= 5*R, 24-Q+w-2*R-delta > 0,
            2*D1 <= U+k+4*r+E-w-2*delta,
            2*D1 >= U+k+(16-2*r-4*E)/3-3*delta]


def verify(emit=None):
    identities()
    seen = set()
    for label, rows in cases():
        proof = eliminate(rows)
        if not proof or label in seen:
            raise ArithmeticError(('QQ', label, rows))
        seen.add(label)
        if emit:
            emit('e10-balance', label, rows, proof)
    if len(seen) != comb(13, 3)+4:
        raise ArithmeticError('incomplete parameter coverage')
    print(f'e10: entry and QQ balance, {len(seen)} certificates including '
          f'{comb(13, 3)} integer triples, 3 exact polynomial identities')


if __name__ == '__main__':
    verify()
