"""Finite rational comparisons for e6-abc ``1–3. No dependence on Vojta.

All heights are measured in units of log(W)/30. In particular δ = P - 112
is not assumed nonnegative. It is a consequence of the radical comparison.
The VV limit argument is checked separately in Lean (AbundanceLimit.lean).
"""

from fractions import Fraction as F
from collections import Counter

from linear import coordinates, eliminate


def claims():
    P, Q, h, alpha, r, cost, x, t, y, u = coordinates(10)
    delta = P-112
    eps = Q-214
    eta = h-62
    E = cost-2*r
    # Without the QQ restriction. The other two sources are already too costly.
    initial = [160*delta < 13, P >= 94, h >= 62, Q >= 188+cost, Q <= 2*P]
    for bad in [136-P >= h, 146-P >= h]:
        yield 'other source', initial+[bad]
    yield 'W in A', initial+[cost >= 15, 2*P >= Q+30]
    yield 'high supplier', initial+[3*cost >= 2*h]
    yield 'fourth supplier', initial+[4*t >= h, 2*cost >= 4*t+15]
    # All bases in the enlarged core have size at least min(17,t)/2.
    yield 'fourth supplier', initial+[4*t >= h, 2*cost >= 5*t]
    qq = initial+[eps >= 2*eta, E >= 0, alpha <= r,
                  alpha <= 2*P-Q, P+alpha >= h+60]
    for bad in [delta < 0, eps+eta > 3*delta, 160*cost >= 4199,
                4*cost >= 105, 8*r >= 105, alpha <= 9,
                4*E >= 33, 4*(eps-2*eta) >= 1, 6*cost >= 7*34]:
        yield 'QQ radical', qq+[bad]
    for bad in [delta > 0, x > 34]:
        yield 'type 20', qq+[x >= 34, 146-P >= x, bad]
    one = qq+[x >= 17]
    for bad in [6*cost >= 3*51+17, 16*cost >= 8*51+17, 136-P >= 2*x]:
        yield 'type 10', one+[bad]
    for bad in [delta > 0, x > 17, eps > 0, eta > 0]:
        yield 'VV', one+[146-P >= 2*x, bad]
    yield 'JV', one+[x <= 4*(2*x-34), 7*x < 136]
    yield 'exponent at least six', qq+[3*E >= 34]
    fourth = qq+[4*t >= 34]
    yield 'T absent from A', fourth+[alpha <= r-t]
    t_in = fourth+[t <= 2*P-Q]
    for bad in [4*t >= 41, 25*t >= 14*F(136, 7)]:
        yield 'size of T', t_in+[bad]
    rho = cost-2*t
    supplier = t_in+[5*cost >= 14*t]
    for bad in [8*t >= 75, 80*rho >= 87*t, 3*t >= 30, 2*t >= F(136, 7),
                6*rho >= 7*t, 3*(r-t) >= 2*t, 2*t <= t+r-t]:
        yield 'second core', supplier+[bad]
    for bad in [136-P-x >= y, 4*t-34 >= y, 146-P-x >= 2*y]:
        yield 'large Y', supplier+[7*x >= 136, y >= t, bad]
    # Two further targets of size at least t cost at least t plus the
    # charge for the enlarged core. The new minimum is at least t/8.
    yield 'two targets', supplier+[8*u >= t, 10*(rho-t) >= 7*u]


def verify(emit=None):
    if F(17, 15)-F(13, 4800) != F(1809, 1600):
        raise ArithmeticError('gap')
    counts = Counter()
    for case, rows in claims():
        proof = eliminate(rows)
        if not proof:
            raise ArithmeticError(case)
        counts[case] += 1
        if emit:
            emit('e6-abc', (case, counts[case]), rows, proof)
    print(f'e6: integer abc only, v <= 1809/1600, {sum(counts.values())} certificates')


if __name__ == '__main__':
    verify()
