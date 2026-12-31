"""Small exact Farkas certificate checker and search routine.

Every coordinate is nonnegative. A row is an affine form required to
be nonnegative, or positive when strict. Coordinate 0 represents 1.
The search can fail to find a certificate. Success always requires a
separate exact linear combination of the original rows.
"""

from fractions import Fraction as F
from math import gcd, lcm


class Form(tuple):
    def scalar(self, other):
        if isinstance(other, Form):
            if len(self) != len(other):
                raise ValueError("wrong dimension")
            return other
        if not isinstance(other, (int, F)):
            raise TypeError(other)
        return Form((other,) + (0,) * (len(self)-1))

    def __add__(self, other):
        return Form(a+b for a, b in zip(self, self.scalar(other)))

    __radd__ = __add__

    def __neg__(self):
        return Form(-a for a in self)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, k):
        if not isinstance(k, (int, F)):
            raise TypeError(k)
        return Form(a*k for a in self)

    __rmul__ = __mul__

    def __truediv__(self, k):
        return self * F(1, k)

    def __ge__(self, other):
        return (self - other, False)

    def __gt__(self, other):
        return (self - other, True)

    def __le__(self, other):
        return (self.scalar(other) - self, False)

    def __lt__(self, other):
        return (self.scalar(other) - self, True)


def coordinates(size):
    return [Form(int(j == i) for j in range(size+1)) for i in range(1, size+1)]


def primitive(row):
    """Normalize by a strictly positive number, never changing a sign."""
    den = lcm(*(a.denominator for a in row))
    ints = [a.numerator * (den // a.denominator) for a in row]
    g = gcd(*ints) or 1
    return [a // g for a in ints]


def validate(rows, proof):
    if not proof or any(not 0 <= i < len(rows) or type(v) is not int or v <= 0
                        for i, v in proof.items()):
        raise ArithmeticError("invalid dual coefficients")
    combined = sum(rows[i][0] * value for i, value in proof.items())
    if max(combined) > 0:
        raise ArithmeticError(("positive coefficient in certificate", combined))
    if combined[0] == 0 and not any(rows[i][1] for i in proof):
        raise ArithmeticError("strict inequality missing")


def eliminate(rows):
    """Find a certificate for infeasibility, else return None.

    Use a primal feasible tableau for the dual problem. Weights are
    nonnegative, sum to at most one and must give a nonpositive vector.
    Maximize the sum on the strict rows. Adding 1 > 0 also detects a
    negative constant. Bland's pivot rule keeps zero pivots finite.
    """
    count = len(rows)
    width = len(rows[0][0])
    ones = Form([1] + [0]*(width-1))
    augmented = list(rows) + [(ones, True)]
    # Integer pivots avoid fractions until a positive objective is found.
    n = count + 1
    basis = list(range(n, n+width+1))
    tableau = []
    for j in range(width+1):
        initial = [x[j] if j < width else 1 for x, _ in augmented]
        slack = [int(i == j) for i in range(width+1)]
        tableau.append(primitive(initial + slack + [int(j == width)]))
    tableau.append([-int(strict) for _, strict in augmented] + [0]*(width+2))
    while tableau[-1][-1] == 0:
        entering = next((i for i, c in enumerate(tableau[-1][:-1]) if c < 0), None)
        if entering is None:
            return None
        choices = [(F(row[-1], row[entering]), basis[j], j)
                   for j, row in enumerate(tableau[:-1]) if row[entering] > 0]
        if not choices:
            raise ArithmeticError("unbounded sum of weights")
        _, _, idx = min(choices)
        pivot = tableau[idx]
        p = pivot[entering]
        for j, row in enumerate(tableau):
            q = row[entering]
            if j == idx or not q:
                continue
            diff = [p*v-q*f for v, f in zip(row, pivot)]
            g = gcd(*diff) or 1
            tableau[j] = [v//g for v in diff]
        basis[idx] = entering
    values = [(b, F(row[-1], row[b])) for row, b in zip(tableau, basis)
              if b < count and row[-1]]
    scale = lcm(*(x.denominator for _, x in values))
    proof = {i: int(val * scale) for i, val in values}
    validate(rows, proof)
    return proof
