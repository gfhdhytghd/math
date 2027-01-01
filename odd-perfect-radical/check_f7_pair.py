"""Check the broader F7 pair certificate, without the F7a product bound."""
from fractions import Fraction as F

from check_f7a import HERE, require, verify


def cells():
    """Use thousandths for all coordinates. Cuts are values of xi + eta."""
    for sign, prefix, cap, ends in [
        (1, "P", 250, [(-276, -10), (-184, 180), (-170, 10), (-120, 110),
                       (-80, 210), (-36, -20), (20, 140), (62, 170),
                       (114, None), (250, None)]),
        (-1, "M", 133, [(-272, None), (-196, None), (-132, None), (-26, None),
                        (133, None)]),
    ]:
        cursor = -340
        number = 0
        for end, cut in ends:
            require(cursor < end <= cap, "incorrect strip")
            require(cut is None or end <= cut < cap, "incorrect cut")
            levels = [None, cap] if cut is None else [None, cut, cap]
            for lower, upper in zip(levels, levels[1:]):
                vertices = [(F(x, 1000), 0 if s is None else F(s-x, 1000))
                            for x in (cursor, end) for s in (lower, upper)]
                number += 1
                yield f"{prefix}{number:02d}", sign, vertices
            cursor = end
        require(cursor == cap, "last endpoint missing")


if __name__ == "__main__":
    verify(HERE / "f7-pair-polynomials.csv", cells, 190)
