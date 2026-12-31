"""Check the endpoint arithmetic and the publication's index, using exact values."""

import argparse
import csv
from fractions import Fraction as F
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def check(condition, label):
    if not condition:
        raise ValueError(label)


def endpoint():
    R = F(17, 15)
    cap = 4 - 2 * R
    check(cap == (2 + R) / 2 + F(1, 6) == F(26, 15), "high Q")
    check(14 - 11 * R - (1 + R) / 4 == 1, "joint deduction")
    G = F(673, 90) - 4 - 2 * R
    rho = G - 2 * (F(1, 4) + R / 4)
    check(G == F(109, 90) and rho == F(13, 90), "low Q")
    gap = F(1, 16) + F(17, 240) + F(119, 9600) - rho
    check(gap == F(37, 28800) > 0, "two distinct bases")
    check(R / 4 + 14 * rho / 3 == F(517, 540) < 1, "small base")
    check(G / 2 - F(1, 4) + 7 * rho / 10 == F(137, 300) < F(1, 2), "large base")

    # After z=R the variables (x, x+2y) range over a rectangle.
    # On it x is the smallest height. Every remaining test is affine.
    vertices = []
    for x, total in product((F(1, 2), G / 2), (2 + R, F(403, 90) - R)):
        y, z = (total - x) / 2, R
        c01, c11, c20 = 2 * x - 1, 2 * y - 1 - R, 2 * z - 2 * R
        check(min(c01, c11, c20) >= 0, "output requirements")
        check(x == min(x, y, z) <= G / 2, "three heights")
        check(x <= c01 + c11 + c20, "three remainders")
        check(2 * x <= 2 * c01 + 2 * c11 + c20, "shift")
        check(x + 2 * y + z <= F(403, 90) and x <= F(9, 10), "Q and J")
        check(1 + z <= 2 * G - F(7, 80) and z <= 3 * G / 2, "external budget")
        check(z >= R and z <= R, "weak bounds force equality")
        vertices.append((x, y, z))
    check((F(1, 2), F(79, 60), R) in vertices, "displayed example")
    print("e6: exact margins and all 4 vertices of the weak 20.11.01 region verified")


def rows(path):
    with path.open(encoding="utf-8-sig", newline="") as file:
        data = list(csv.DictReader(file))
    by_id = {row["id"]: row for row in data}
    check(len(by_id) == len(data), f"duplicate ID in {path.name}")
    return by_id


def index(regenerated):
    table = rows(ROOT / "e10-labels.csv")
    check(len(table) == 139, "table size")
    if regenerated is not None:
        check(rows(regenerated) == table, "upstream table mismatch")
        print("e10: regenerated table matches all 139 entries by ID and field")
    mapping = rows(ROOT / "label-index.csv")
    expected = {key for key, row in table.items() if row["status"] == "open"}
    check(len(expected) == 23 and mapping.keys() == expected, "open IDs")
    for key, item in mapping.items():
        row = table[key]
        check(all(item[col] == row[col] for col in ("K", "k", "U", "source")), key)
        check(item["source_status"] == row["status"], key)
        K, k = int(row["K"]), int(row["k"])
        if row["source"] == "QQ":
            proof, section = "research/e10-qq.md", 7
        else:
            check(row["source"] == "QE", key)
            proof = "research/e10-reduction.md"
            section = 1 if K + k != 4 else (3 if k in (1, 2) else 2)
        check((item["proof"], item["section"]) == (proof, str(section)), key)
        check(f"\n## {section}. " in (ROOT / proof).read_text(encoding="utf-8"), key)
        check(item["auxiliary"] == "research/e10-angles.md", key)
        check((ROOT / item["auxiliary"]).is_file(), key)
    print("e10: all 23 open IDs, parameters, filenames and section numbers verified")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("regenerated", nargs="?", type=Path, help="CSV from upstream --emit")
    args = parser.parse_args()
    endpoint()
    index(args.regenerated)
