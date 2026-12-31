#!/usr/bin/env python3
"""Finite part of the k=1 argument. Run with Python 3.10 or later.

python3 research/k1.py --dump writes one independently checked rational
certificate per leaf to stdout as JSON lines. No solver is required.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import json
import sys

from linear import coordinates, eliminate, validate


def allocations():
    # The rows are ordered by size, not by the number of shares.
    for n in range(1, 5):
        for part in product(range(1, 5), repeat=n):
            K = 9 - sum(part)
            if 0 <= K <= 4:
                yield K, part


def verify(dump=False, emit=None):
    counts = Counter()
    leaves = Counter()
    for K, part in allocations():
        n = len(part)
        counts['ordered'] += 1
        R, r, E, s, P, Q, t, m, *x = coordinates(n+8)
        gamma, omega = 2*r + E, 2*P - Q
        C, v = Q/2 - s, 2*s - 2*R - 1
        y = r - t
        external = 4*r + E - K - s
        J, V = 4*R - P, 10 - P
        common = [
            R >= F(623, 270), R > r+1, gamma <= F(22, 5),
            P <= 10, P <= 4*R, omega > 0, Q >= 2*R+8+gamma,
            C <= F(9, 2), v >= 0, s <= R+1+r, external >= 0,
            y >= 0, y < 1, m >= s, m >= 4*t, E >= m-4*t,
            2*sum(x)-sum(part)+v+omega <= 4*r+E,
        ]
        for i, j in enumerate(part):
            common.extend([2*x[i] >= j, x[i] > j-1, x[i] <= 1+r])
            if i:
                common.append(x[i] >= x[i-1])
                common.append(x[i] > y)
        if n >= 2:
            common.append(x[-2] <= r)
        for i, j in combinations(range(n), 2):
            common.append(x[j] >= min(part[i], part[j]))

        def certificate(tag, constraints, desc=()):
            if any(type(row) is not tuple for row in constraints):
                raise TypeError((tag, constraints))
            proof = eliminate(constraints)
            if proof is None:
                return False
            validate(constraints, proof)
            leaves[tag] += 1
            if emit:
                emit("e10-alternative", (K, part, desc, tag), constraints, proof)
            if dump:
                # Index the original inequalities from zero. The constant
                # is the first coordinate in each row.
                print(json.dumps(dict(K=K, part=part, branch=desc,
                                      result=tag, proof=proof,
                                      rows={i: [list(map(str, constraints[i][0])),
                                                constraints[i][1]] for i in proof})))
            return True

        if certificate('common', common):
            continue
        counts['after common'] += 1
        for small in (0, 1):
            # At most one row has size <= r-t. If there are exactly three
            # larger rows they satisfy the two-column angle lemma.
            big = n-small
            if big > 3 or (big == 3 and sum(part[small:]) % 2):
                counts['angle parity or count'] += 1
                continue
            rows = common+[x[0] <= y if small else x[0] > y]
            if big == 3:
                A, B = x[-1], x[-2]
                rows.extend([B <= x[-3], A >= B+1, 2*B >= A+F(1, 2)])
            if certificate('sizes', rows, (small,)):
                continue

            # The one-share row smaller than 2/3, if any, must be first.
            # It forces every row giving at least two shares to have size >= 2.
            cuts = [[x[0] >= F(2, 3)]]
            if part[0] == 1:
                cuts.append([x[0] < F(2, 3)] +
                            [w >= 2 for w, j in zip(x, part) if j >= 2])
            # Among big rows at most one need not send a share to T.
            for exempt, shift, returned in product(range(small-1, n), range(len(cuts)), (0, 1)):
                desc = (small, exempt, shift, returned)
                case = rows + cuts[shift]
                for i in range(small, n):
                    case.append(x[i] <= 1+y if i == exempt else 2*x[i] >= part[i]+t)
                if returned:
                    case.extend([v >= t, 2*m-t >= 2*s])
                else:
                    case.append(s <= R+1+r-t)
                if certificate('branches', case, desc):
                    continue
                counts['individual'] += 1
                # Criterion I, and criterion II if a multi-share Q row or
                # the second Q share is missing.
                test1 = 10*Q - 13*s + F(2, 5)*(F(7, 4) - omega) <= 111
                test2 = Q/2 - 9*s/10 - omega/4 < F(53, 12)
                one = 2*sum(x) <= J+external+V+x[-1]
                multi = [w for w, j in zip(x, part) if j >= 2]
                flags = [('weight I', [test1]), ('at most one Q', [one, test2])]
                if multi:
                    flags.append(('no multiple Q', [2*sum(multi) <= J+external, test2]))
                else:
                    flags.append(('all single', [test2]))
                for flag, tests in flags:
                    if not certificate(flag, case + tests, desc):
                        raise ArithmeticError(('no proof', K, part, desc, flag))
    if not dump:
        print(f"k=1: {counts['ordered']} ordered lists, {counts['individual']} final branches, "
              f"{sum(leaves.values())} exact dual certificates")
        print("k=1:", dict(sorted(leaves.items())))
    return counts, leaves


if __name__ == '__main__':
    verify('--dump' in sys.argv[1:])
