#!/usr/bin/env python3
"""Check exported infeasibility certificates without the search code.

Usage: python3 -B research/replay.py FILE
Row [a, strict] requires a[0]+sum(a[j]*x[j], j>0) >= 0, or > 0
for a strict row. All x[j] are nonnegative. This script checks arithmetic
and coverage counts only. It does not derive the rows from the papers.
"""
import argparse
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path


EXPECTED = {'e6-upper': 100, 'e6-abc': 40, 'e6-core': 59, 'entry': 47, 'e6-lower': 127, 'e10-QQ': 7, 'e10-QE': 68,
            'e10-ranges': 58, 'e10-supplier': 49, 'e10-balance': 290, 'e10-zero': 9, 'e10-alternative': 537}


def check(record):
    matrix = []
    flags = []
    for row, strict in record['rows']:
        if not row or type(strict) is not bool or any(type(a) is not str for a in row):
            raise ValueError('malformed row')
        if matrix and len(row) != len(matrix[0]):
            raise ValueError('inconsistent dimension')
        matrix.append([Fraction(a) for a in row])
        flags.append(strict)
    if not matrix or not record['weights']:
        raise ValueError('empty certificate')
    sums = [Fraction(0)] * len(matrix[0])
    positive = False
    previous = -1
    for i, w in record['weights']:
        if type(i) is not int or not previous < i < len(matrix):
            raise ValueError('bad row index')
        if type(w) is not int or w <= 0:
            raise ValueError('expected a positive integer')
        for j, a in enumerate(matrix[i]):
            sums[j] += w * a
        positive |= flags[i]
        previous = i
    if any(v > 0 for v in sums) or (sums[0] == 0 and not positive):
        raise ArithmeticError(f'no contradiction from weights, sum = {sums}')


def replay(path):
    counts = Counter()
    seen = set()
    with path.open(encoding='utf-8') as inp:
        for lineno, line in enumerate(inp, 1):
            try:
                record = json.loads(line)
                key = (record['group'], json.dumps(record['case'], sort_keys=True))
                if key in seen:
                    raise ValueError('duplicate case')
                check(record)
                seen.add(key)
                counts[key[0]] += 1
            except Exception as err:
                raise ValueError(f'line {lineno}: {err}') from err
    if counts != EXPECTED:
        raise ValueError(f'unexpected coverage: {counts}')
    print(f'Independent arithmetic replay passed: {sum(counts.values())} certificates')
    print(dict(counts))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('file', type=Path)
    replay(parser.parse_args().file)
