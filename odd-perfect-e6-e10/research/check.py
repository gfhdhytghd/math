#!/usr/bin/env python3
"""Recheck the small, finite parts of the notes with the standard library.

The curve reductions, source rules, and analytic inputs are hypotheses.
No solver or computation in the original private environment is used.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from pathlib import Path
import argparse
import csv
import json

ROOT = Path(__file__).resolve().parent.parent


def require(ok, name):
    if not ok:
        raise ArithmeticError(name)


def table():
    with (ROOT / 'e10-labels.csv').open(encoding='utf-8-sig', newline='') as inp:
        rows = list(csv.DictReader(inp))
    require(len({r['id'] for r in rows}) == len(rows) == 139, 'CSV size or duplicate key')
    require(Counter(r['status'] for r in rows) == Counter({'screen-1': 98, 'screen-2': 18, 'open': 23}), 'screens')
    open_labels = set()
    for r in rows:
        if r['status'] != 'open':
            continue
        require(all(int(r[key]) == 0 for key in ['lambda', 'h', 'c', 'i']), r)
        K, k = int(r['K']), int(r['k'])
        require(int(r['U']) == 10 - K - k, r)
        require(r['id'] == f"0:0:0:0:{K}:{k}:0-{r['source']}", r)
        open_labels.add((r['source'], K, k))
    require(open_labels == ({('QQ', K, 0) for K in range(1, 5)}
                            | {('QE', K, k) for K, k in product(range(5), repeat=2) if K + k <= 5}),
            open_labels)
    print('e10: 139 distinct CSV labels, including 4 open QQ and 19 open QE')
    return open_labels


def remainder(left, right, mod=11):
    """Ascending coefficients. Only for the finite field check in the notes."""
    a = list(left)
    while len(a) >= len(right):
        k = a[-1] * pow(right[-1], -1, mod) % mod
        start = len(a) - len(right)
        for j, value in enumerate(right):
            a[start + j] = (a[start + j] - k * value) % mod
        while a and not a[-1]:
            a.pop()
    return a


def squarefree_test():
    # F_5(t)^3 - 1, the case of a constant external cofactor in e10-large.
    poly = [0] * 13
    for terms in product(range(5), repeat=3):
        poly[sum(terms)] += 1
    poly[0] -= 1
    deriv = [(i * n) % 11 for i, n in enumerate(poly)][1:]
    while deriv:
        poly, deriv = deriv, remainder(poly, deriv)
    require(len(poly) == 1 and poly[0] % 11, 'F_5^3 - 1 has a multiple root')


def identities():
    # Finite field polynomial identity checks. In each variable the degrees
    # in these identities are less than 11. p' C = p U is substituted first.
    for p, u, du, t, dt in product(range(11), repeat=5):
        # CU' and CT' are represented by du and dt. P_1 = pU - T.
        p1 = p*u - t
        cdp1 = p*u*u + p*du - dt
        jac = u*dt - t*du - t*u*u
        require((jac + u*cdp1 - (du + u*u)*p1) % 11 == 0, 'second derivative')
    for p, u, B, dB in product(range(11), repeat=4):
        # dB means CB' and dG means CG'.
        t = dB - 2*B*u
        G = p*p + p + B
        dG = (2*p + 1)*p*u + dB
        require((2*u*G - dG - (p*u - t)) % 11 == 0, 'first derivative')
        require((t*t + t*u + B*u*u - G*u*u - (t-p*u)*(t+p*u+u)) % 11 == 0,
                'logarithmic derivative norm')
    # J = F5(Z)/p. The subdisk argument evaluates F5(Z^2).
    f5 = lambda z: sum(z**i for i in range(5))
    for z in range(11):
        require((f5(z*z) - f5(z)*f5(-z)) % 11 == 0, 'squaring at fifth roots')
        if f5(z) % 11 == 0:
            require(f5(-z) % 11 != 0, 'opposite fifth roots')
    print('e10: squarefree auxiliary polynomial and four identities over F_11')


def large(open_labels):
    labels = {('QE', K, k) for k in (3, 4) for K in range(6-k)}
    require(labels <= open_labels and len(labels) == 5, 'k >= 3 labels')
    squarefree_test()
    identities()
    # These bounds are written as positive rational differences to catch
    # rounding at the borderline cases.
    bounds = {
        'unbounded a': F(3, 5)*F(43, 10) - F(12, 5),
        'mutual': 2 + F(8, 3) - F(22, 5),
        'a >= 6': F(86, 110) - F(3, 4),
        'ordinary Q': F(3, 2) + F(5, 7) - F(11, 5),
        'main selection, a = 4': F(4, 7) + F(66, 70) - F(3, 2),
        'main selection, a >= 6': F(1, 2) + F(21, 20) - F(3, 2),
        'large q, small common power': F(9, 2) - F(7, 2)*F(2, 3) - F(5, 3),
        'large q, large common power': F(8, 9) + F(3, 10) - (1 + F(4, 27)),
        'large q, no correction': F(32, 45) - F(7, 10),
        'large q, correction': F(7, 9) + F(3, 10) - (1 + F(2, 27)),
        'large p, a = 4': F(66, 5) - F(110, 9),
        'large p, a >= 6': 14 - F(23, 2),
        'unit H derivative': F(18, 44) + F(3, 10) - F(7, 10),
        'second derivative': F(21, 40) - F(1, 2),
        'D = 0 elimination': 1551 * 3 - 3872,
        'large HZW': F(1, 2) + F(66, 10) - 7,
        'complement with correction': F(1, 2) + F(3, 10) + F(5, 24) - 1,
        'complement k = 4': F(1, 2) + F(2, 5) + F(1, 8) - 1,
        'unit HW': F(3, 5) - (F(7, 8) - F(3, 10)),
    }
    for key, margin in bounds.items():
        require(margin > 0, (key, margin))
    require(bounds['large q, correction'] == F(1, 270), 'corrected q margin')
    require(F(21, 11)*F(11, 40) == 3 - 9*F(11, 40) == F(21, 40), 'slope intersection')
    # Eliminate c: 15L < 8m+48c and 97c < 44S-7m-2L.
    require((97*15 + 48*2, 97*8 - 48*7, 48*44) == (1551, 440, 2112), 'elimination')
    print(f'e10: {len(bounds)} strict margins and {len(labels)} k >= 3 labels')
    return labels


def k2(open_labels):
    labels = {('QE', n, 2) for n in range(4)}
    require(labels <= open_labels, 'k = 2 labels')
    # Each row is L, C0, alpha, epsilon and delta0 from e10-k2.
    rows = [
        (2, 4, 0, 0, 0),
        (F(11, 6), F(373, 100), F(1, 100), 0, 0),
        (F(3, 2), 3, F(31, 100), 0, 0),
        (F(7, 4), F(7, 2), F(11, 100), 0, 0),
        (F(7, 4), F(169, 50), F(3, 20), F(1, 20), F(1, 100)),
    ]
    tight = []
    positive = []
    for row_index, row in enumerate(rows, 1):
        L, C, alpha, eps, delta = map(F, row)
        v = 1 + delta
        margins = [
            F(7, 10)/L + C/10 + F(1, 4) + eps/2 - v,
            F(1, 2) + C/10 + (F(1, 2) + alpha + eps)/4 - v,
            F(5, 4)/L + C/10 - v,
            F(17, 3)/L + C - F(77, 12)*v,
            F(4, 3)/L + C/10 - v - alpha*(F(4, 3) - F(4, 3)/L),
            2 - v - 2*alpha,
        ]
        require(F(1, 2) + eps <= 1/L and 2*eps >= delta, ('monotone', row))
        for col, margin in enumerate(margins, 1):
            require(margin >= 0, (row_index, col, margin))
            if margin == 0:
                tight.append((row_index, col))
            else:
                positive.append(margin)
    # Only C > 4 and C > 7/2 can have zero margin after replacing C by C0.
    require(tight == [(1, 1), (4, 1)], tight)
    require(min(positive) == F(1, 2000), min(positive))
    R = F(623, 270)
    require(3 + 2*(R+1)/9 > F(373, 100), 'mutual sixth power')
    require(3 + 4*(R+1)/13 > 4, 'mutual eighth power or higher')
    require(3 + (R+1)/3 > 4 and 12 - 4*R < 3, 'no return share')
    require(F(3) + (6 - F(11, 5))/10 == F(169, 50), 'single return share')
    print('e10: k=2, 5 weight rows x 6 inequalities, 2 strict endpoints, 4 labels')
    return labels


def k1(open_labels, emit=None):
    import k1 as single
    labels = {('QE', n, 1) for n in range(5)}
    require(labels <= open_labels, 'k = 1 labels')
    counts, leaves = single.verify(emit=emit)
    require((counts['ordered'], counts['individual'], sum(leaves.values())) ==
            (165, 62, 537), 'k=1 certificate coverage')
    for i, row in enumerate([
            (1, 0, F(11, 100), F(9, 2)),
            (F(9, 10), F(1, 4), F(1, 20), F(53, 12)),
            (F(13, 20), F(1, 50), 0, F(1103, 200))], 1):
        theta, eps, alpha, C = map(F, row)
        pay = F(1, 2) + eps
        require(7*theta/3 + C > F(77, 12), 'large p and unit W')
        b_bound = 3*theta/10 + C/10 + pay/2
        # Row 1 has the strict input C > 9/2.
        require(b_bound > 1 or (i == 1 and b_bound == 1), 'unit p,q and large B degree')
        require(3*theta/4 + C/10 > 1, 'two fibers of W')
        for S in (F(1, 4), F(11, 40)):
            require(2*theta*S + pay*max(1-3*S, 7*S/11) + C/10 >= 1,
                    ('unit H derivative', i, S))
        if i == 3:
            continue
        require(C/3 > 1+2*alpha, 'large q and unit W')
        require(2*theta/3 + C/10 > 1+2*alpha/3, 'large q and W')
        require(5*theta/8 + C/10 > 1, 'large p and W')
        require(theta < 2*(pay+alpha), 'Z multiplicity minimizer')
        require(3*theta/8 + (theta/2+C)/10 + (pay+alpha)/4 > 1, 'large H and Z')
        require(2*theta/5 + C/10 + (pay+alpha)/4 > 1, 'large Z, unit H')
    print('e10: k=1, 3 weight rows and 5 labels')
    return labels


def qq(open_labels, emit=None):
    from binary import check_qq
    from linear import coordinates, eliminate
    labels = {('QQ', K, 0) for K in range(1, 5)}
    require(labels <= open_labels, 'QQ labels')
    check_qq()

    R, r, E, Q, s, omega, d = coordinates(7)
    base = [Q <= 5*R, Q >= 2*R+8+2*r+E, s > R,
            24-Q+omega-R-s >= 0, 24-Q+omega-R-s >= omega-r]
    cases = [
        [11*r+7*E >= 16], [2*r+E >= 3],
        [r >= 1, d >= 7, 2*d <= 9+4*r+E-omega-2*(s-R)],
        [r >= 1, 7*E >= 5], [r >= F(5, 4), E >= F(1, 3)],
        [r >= F(3, 2)], [E >= F(2, 3), r >= F(34, 33)],
    ]
    for i, extra in enumerate(cases):
        rows = base + extra
        proof = eliminate(rows)
        require(proof, ('QQ necessary conditions', i))
        if emit:
            emit('e10-QQ', i, rows, proof)
    require(2*(1-F(4, 33)) > F(5, 7), 'high powers')
    require({1, 2, 3, 4} == {1, 2, pow(2, -1, 5), -1 % 5}, 'two fourth powers')
    print('e10: QQ, binary polynomial identities and 7 linear certificates, 4 labels')
    return labels


def zero_necessary(emit=None):
    from binary import check_large_q
    from linear import coordinates, eliminate
    check_large_q()
    R, r, E, Q, s, t, n, K, l = coordinates(9)
    gamma, y = 2*r+E, r-t
    base = [Q >= 2*R+8+gamma, Q < 20, Q <= 5*R, s > R,
            n >= s+l, n >= 4*t, E >= n-4*t, K+s <= 4*r+E, r >= t]
    cases = [[gamma >= 4], [gamma >= R/2+2], [K+E >= 4], [y >= 1]]
    three = base+[K >= 3]
    tests = [[R <= F(19, 5)], [E >= 1], [E >= s/3],
             [n <= 4*t, 2*y+E >= 2-l/2], [n <= 4*t, y >= F(2, 3), E >= F(2, 3)-l/2]]
    for i, rows in enumerate([base+case for case in cases]+[three+test for test in tests]):
        proof = eliminate(rows)
        require(proof, ('k=0, Q <= 5R', i))
        if emit:
            emit('e10-zero', i, rows, proof)
    # At most one j >= 3 and at most two j >= 2, each j <= 3.
    left = []
    for n in range(1, 5):
        for part in combinations_with_replacement(range(1, 4), n):
            if part.count(3) <= 1 and part.count(1) >= n-2 and sum(part) >= 7:
                left.append(part)
    require(left == [(1, 1, 2, 3)], left)
    require(F(2, 3)+F(3, 2) > 2, 'mixed suppliers')
    print('e10: k=0 QE, large-q identities, 9 certificates and one row pattern for Q <= 5R')


def verify(emit=None):
    import abc_endpoint
    import balance
    import core
    import decic_ranges
    import entry
    import lower
    import sixth
    import supplier
    sixth.verify(emit=emit)
    abc_endpoint.verify(emit=emit)
    core.verify(emit=emit)
    entry.verify(emit=emit)
    lower.verify(emit=emit)
    original = table()
    decic_ranges.verify(emit=emit)
    supplier.verify(emit=emit)
    balance.verify(emit=emit)
    import endgame
    common = endgame.verify(emit=emit)
    double = qq(original, emit)
    covered = common | double
    require(len(common) == 19 and len(double) == 4 and covered == original, covered ^ original)
    positive = large(original) | k2(original) | k1(original, emit)
    require(positive == {v for v in common if v[2] > 0}, positive)
    zero_necessary(emit)
    print(f"e10: all {len(covered)} open labels indexed, "
          f"{len(positive)} also in the separate k-positive proofs")

def export(path):
    """Save all affine systems, including rows with zero multiplier."""
    records = []

    def collect(group, case, rows, proof):
        records.append(dict(group=group, case=case,
                            rows=[[list(map(str, row)), strict] for row, strict in rows],
                            weights=sorted(proof.items())))

    verify(collect)
    with path.open('x', encoding='utf-8') as output:
        for record in records:
            print(json.dumps(record, separators=(',', ':')), file=output)
    print(f'Exported {len(records)} exact linear certificates to {path}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--export', type=Path, metavar='NEW-FILE',
                        help='write systems and positive multipliers for replay.py')
    args = parser.parse_args()
    if args.export:
        export(args.export)
    else:
        verify()
