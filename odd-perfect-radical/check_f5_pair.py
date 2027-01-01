"""F5, t=1 and D=xy. Two distinct quartic suppliers."""
from fractions import Fraction as F

from check_f5_mixed import HERE, check, read_table, require


def cells():
    """Numbers under the horizontal cut are thousandths of xi."""
    for label, sign, cap, power, bits, ends in [
        ("LP", 1, 130, 1281, 729, [-210, -96, -42, -4, 0, 130]),
        ("LM", -1, 130, 1281, 729, [-145, -6, 0, 130]),
        ("HP", 1, 60, 1502, 1007, [-144, -65, -34, -3, 0, 60]),
        ("HM", -1, 60, 1502, 1007, [-144, -64, -34, -22, 0, 60]),
    ]:
        left = -251
        for count, right in enumerate(ends, 1):
            require(left < right <= cap, "bad endpoint")
            # Negative strips include a small extra part below eta = 0.
            require(right <= 0 or left >= 0, "missing cut at zero")
            vertices = []
            for t in [left, right]:
                lower = -3 if right <= 0 else t
                for s in [lower, cap]:
                    vertices.append((F(t, 1000), F(s-t, 1000)))
            yield f"{label}{count}", sign, vertices, bits, F(power, 1000)
            left = right
        require(left == cap, "missing final strip")


def main():
    polys = read_table(HERE / "f5-pair-polynomials.csv")
    require(set(polys) == {c[0] for c in cells()}, "wrong cell list")
    print("cell / terms / expanded / mod 2 / mod 3 / upper ppm")
    for label, sign, vertices, bits, power in cells():
        p = polys[label]
        print(label, len(p), *check(p, sign, vertices, bits, power))
    print(f"Verified {len(polys)} cells, {sum(map(len, polys.values()))} input terms.")


if __name__ == "__main__":
    main()
