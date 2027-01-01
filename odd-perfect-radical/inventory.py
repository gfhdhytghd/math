"""Generate and verify exact impossibility certificates for the two decic lists.

Python 3.9+. With --cases provide the upstream cases directory. Without it,
fetch the two public CSVs from one pinned upstream commit and check their SHA256.
The verifier does not call a solver and rejects missing cases or subbranches.
See ten-ledger.md for the input and the linked proofs, in particular
combined-cost.md and simple-shares.md. All seven variables are nonnegative.
"""
import argparse
import csv
import hashlib
import io
import json
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import sys
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "odd-perfect-e6-e10" / "research"))
import linear

PIN = "91ac0a3293c4b66540c807f4924cb69d70a98d2f"
UPSTREAM = "undertaker8-6/Radical-Bound-for-Odd-Perfect-Numbers-e6-e10"
DIGESTS = {
    "T20": "086859627d150bc447b71171fdbd39f391cf89bff92d88fb61793d1424040ef1",
    "T11": "1a8c9c574bf14a0a22ca14d3b8c08ba3590818d4b59ff475ac63eed1ce34e345",
}
R, P, w, r, E, x, y = linear.coordinates(7)
Q, beta, gamma, high = 2*P-w, 10-P, 2*r+E, 4*r+E
SINGLE_LOW = (0, 0, 0, 1, F(4, 3), F(9, 5), F(23, 10),
              3, F(10, 3), F(19, 5), F(43, 10))
MIXED = {(1, 2): F(1, 2), (1, 3): F(1, 6), (2, 3): F(2, 5),
         (2, 4): F(1, 5), (1, 2, 3): F(13, 20)}


def require(ok, text):
    if not ok:
        raise ValueError(text)


def read_cases(directory):
    labels = []
    for group, expected in DIGESTS.items():
        name = group + ".csv"
        if directory:
            raw = (directory / name).read_bytes()
        else:
            url = f"https://raw.githubusercontent.com/{UPSTREAM}/{PIN}/cases/{name}"
            with urlopen(url, timeout=40) as response:
                raw = response.read()
        require(hashlib.sha256(raw).hexdigest() == expected, name + " SHA256 mismatch")
        labels.extend(csv.DictReader(io.StringIO(raw.decode("utf-8-sig"))))
    require(len(labels) == len({z["id"] for z in labels}) == 8707, "unexpected labels")
    return labels


def partitions(n, maximum):
    if not n:
        yield ()
        return
    for j in range(1, min(n, maximum) + 1):
        for rest in partitions(n-j, j):
            yield (j,) + rest


def check_low():
    for u, target in enumerate(SINGLE_LOW):
        def bound(p):
            groups = set(p)
            gain = max([0] + [v for combo, v in MIXED.items() if set(combo) <= groups])
            return u - 2*len(groups) + int(1 in groups) + 2*gain
        require(min(map(bound, partitions(u, u))) == target, f"U={u}")


@lru_cache(None)
def external_discount(K, count, price, rate):
    # a+1 is prime for any row costing less than one per W-share.
    exponents = (4, 6, 10, 12, 16, 18, 22, 28, 30, 36)
    saved = [F(0)]
    for a in exponents[:K]:
        saved.append(saved[-1] + max(0, (2-price*(a-4))/a))
    slots = 2 if rate == F(1, 3) else 3
    return max(rate*j + saved[K-j] for j in range(min(K, slots*count)+1))


def external_bounds(K, extras):
    for price in (F(0), F(1, 3), F(1)):
        target = gamma + price*E
        yield target >= K-external_discount(K, 0, price, F(1, 3))
        size = 0
        for count, item in enumerate(extras, 1):
            size += item
            for rate in (F(1, 3), F(1, 2)):
                yield target >= K+rate*size-external_discount(K, count, price, rate)


def models(z, double):
    """Yield all the cases of the disjunctive bounds. Rows are (form, strict)."""
    b, lam, h, c, K, k, i, U = (int(z[key]) for key in
                                 ("b", "lambda", "h", "c", "K", "k", "i", "U"))
    g = 2 if z["id"].startswith("T20") else 1
    KZ = 2-g
    sources = [(x, z["H_inputs"], k, b)]
    if b == 1:
        sources.append((y, z["L_inputs"], i, 1))

    def weight(letter):
        return sum(v*m.count(letter) for v, m, _, _ in sources)

    def bound(expression):
        return expression >= 0 if double else expression > 0

    dQ, dJ, dV, dE = map(weight, "QJVE")
    cofactor = 2*x+2*y-2*R-k-i
    low = max(0, U-1) if double else SINGLE_LOW[U]
    rows = [
        5*R > 11, Q >= 2*R+8+gamma, P <= 10, P+lam <= 4*R,
        gamma >= F(7, 10), x >= R, x >= y, 4*R >= P+lam+dJ,
        beta >= dV, high >= K+KZ*R+dE, 2*beta >= c,
    ]
    if b == 2:
        rows.append(y <= 0)
        # ten-double.md disposes of this entire branch, separately from the LP.
    else:
        rows.append(y <= r+int(i+k > 0))
        if U:
            rows.append(r >= (1 if U >= 2 else F(1, 2)))
    if U >= 3:
        rows.append(r >= (1 if U >= 4 else F(2, 3)))
    if U >= 7 and KZ:
        rows.append(gamma >= 3)
    if U >= 7 and K:
        rows.append(gamma >= F(5, 2))
    for v, m, j, bz in sources:
        rows += [2*v >= bz*R+j, v <= R+int(j > 0)+r,
                 bound(v-(bz-1)*R-max(0, j-1))]
        if double:
            rows.append(v >= (bz if bz >= 2 else 0)*R+(j if j >= 2 else 0))
            rows.append(v <= (R if bz == 1 else 0)+int(j == 1)+r)
        if "J" in m:
            rows += [10000*v >= 5857*R, 10000*v <= 34143*R]
        if "V" in m and j:
            rows += [1000*v >= 527, 1000*v <= 9473]
        if m == "EE":
            rows.append(gamma >= v*F(5, 4))
    if "E" in z["H_inputs"]:
        rows.append(gamma >= x/2+F(7, 20))
    if g == 2:
        rows += [2*Q <= 8*R+P, 4*Q <= 20*R+P]
    else:
        rows.append(gamma >= R/2+F(7, 20))

    joint = sum((2 if m in {"JV", "VJ"} else int(m in {"VV", "JJ"}))*v
                for v, m, _, _ in sources)
    rows.append(6*R+1 > 2*P+lam+joint)
    repeated = sum(v for v, m, _, _ in sources if set(m) <= set("QV"))
    excluded = sum(v for v, m, _, _ in sources if set(m) <= set("JE"))
    spare = 24-Q+w-(g-1)*R-h-repeated
    correction = 38-6*P+4*w+4*R-h-lam-K+5*r+E-2*excluded
    rows += [bound(spare), bound(correction), bound(correction-r+high-cofactor-low)]

    cuts = [("all", [])]
    if h:
        d = 22-Q-h
        rows.append(10*(d-1) >= beta)
        if h >= 2 and c:
            rows.append(beta+w >= 2)
        cuts = [("d", [10*(d-2) >= beta]), ("beta", [9*beta >= 10])]

    def split(choices):
        return [(p + "/" + q, left + right)
                for p, left in cuts for q, right in choices]

    if g == 2:
        cap = 10*R+2*P
        names = [m for _, m, _, _ in sources]
        if double:
            # t20-laurent.md (1). The upper bound on 2Q is common.
            cuts = split([("cap", [3*Q <= cap]),
                          ("monomial", [P > 3*R, 2*Q >= 8*R+P])])
            # binary-variable.md and qq-derivative.md, conditional on Q>5R.
            local = [Q > 5*R, 8*P-Q >= 16*R,
                     2*R+2*(h//2)+int(z["L_inputs"] == "QQ")*2*y <= P]
            if z["H_inputs"] == "QQ":
                # x <= R+k would let us include H as well, giving 4R > P.
                local.append(x > R+k)
            cuts = split([("five", [Q <= 5*R]), ("above", local)])
        elif any("J" in m for m in names):
            # j-disks.md. All Z and p degrees are proportional on the disks.
            rows.append(3*Q < cap)
            local = [Q > 5*R, 8*P-Q >= 16*R]
            if z["L_inputs"] == "QQ":
                local.append(2*R+2*y < P)
            above = [("above", local)]
            if h or k:
                full = [2*R+2*(h//2)+int(z["L_inputs"] == "QQ")*2*y < P]
                if z["H_inputs"] == "QQ":
                    full.append(x > R+k)
                above = [("W-unit", local+full)]
                covered = (c or (i and ("J" in names[1] or names[1] == "QQ")) or
                           (k >= 2 and names[0] == "QQ") or
                           (h >= 2 and k and names[0] in {"QJ", "JQ", "QQ"}))
                if not covered:
                    above.append(("W-large", local+[h*P <= 10*w]))
            cuts = split([("five", [Q <= 5*R])] + above)
        elif "QQ" in names:
            rows.append(3*Q < cap)
        else:
            # A violation requires an exceptional large-p disk.
            cuts = split([("cap", [3*Q < cap]), ("disk", [3*Q >= 16*R])])

    if b == 1:
        # j-share.md applies in either orientation.
        for key, payer, other in (("H", x, y), ("L", y, x)):
            if "J" in z[key+"_inputs"]:
                rows.append(2*Q <= 15*R-4*payer)
                cuts = split([(key+"-size", [Q <= 7*R-2*payer]),
                              (key+"-cross", [other >= P+payer-3*R])])

    # Joint costs, with a donor counted once even if it pays several targets.
    extras = [x]*z["H_inputs"].count("E") + [R]*KZ
    if b == 1:
        extras.extend([y]*z["L_inputs"].count("E"))
        if "J" in z["H_inputs"] and "J" in z["L_inputs"]:
            rows.append(2*Q <= 15*R-4*x-4*y)
            cuts = split([("twoa", [Q <= 7*R-2*x-2*y]), ("twob", [P+x <= 3*R])])
    rows.extend(external_bounds(K, extras))
    if U >= 7 and extras:
        cuts = split([("u1", [r >= 2]), ("u2", [gamma >= 2+extras[0]/2])])

    if double and max(i, k) >= 2:
        # W repeats need disjoint, simple companions. No payer of W can count.
        single_z = int(lam == 0 and b == 1)
        rows.append(2*(max(i, k)-single_z*R) <= gamma-K+external_discount(K, 0, F(0), F(1, 3)))
        rows.append(max(i, k) <= single_z*R+r)
    # t20-source.md and t11-source.md settle the other s directly.
    allow_one = g == 1 and b == 2 and U <= 5
    for s in range(1 + int(allow_one)):
        external_A = w-s*R-c
        fixed = [
            external_A >= 0, Q >= (g-s)*R+h-c+dQ,
            high >= external_A+cofactor+low,
            bound(spare-external_A+r), bound(correction-external_A+r),
        ]

        for name, extra in cuts:
            yield f"{s}/{name}", rows+fixed+extra


def classify(z):
    answers = {}
    for double, tag in ((False, "single"), (True, "double")):
        if double and z["b"] == "2":
            answers[tag] = "ten-double.md"
            continue
        proofs = {}
        for key, rows in models(z, double):
            proof = linear.eliminate(rows)
            if proof is None:
                break
            proofs[key] = {str(i): value for i, value in sorted(proof.items())}
        else:
            answers[tag] = proofs
    return z["id"], answers


def check_label(z, answers):
    require(isinstance(answers, dict) and set(answers) <= {"single", "double"}, z["id"])
    for tag, answer in answers.items():
        double = tag == "double"
        if answer == "ten-double.md":
            require(double and z["b"] == "2" and z["id"].startswith("T11"), z["id"])
            continue
        expected = dict(models(z, double))
        require(isinstance(answer, dict) and set(answer) == set(expected), z["id"])
        for key, rows in expected.items():
            proof = answer[key]
            require(isinstance(proof, dict) and all(i == str(int(i)) for i in proof), key)
            linear.validate(rows, {int(i): value for i, value in proof.items()})


def unique(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), "duplicate key")
    return result


def verify(labels, proofs):
    require(set(proofs) <= {z["id"] for z in labels}, "unknown id")
    stats = Counter()
    stream = io.StringIO()
    out = csv.writer(stream, lineterminator="\n")
    out.writerow(["id", "upstream", "single", "double", "both_excluded"])
    for z in labels:
        key = z["id"]
        ans = proofs.get(key, {})
        check_label(z, ans)
        def flag(tag):
            if tag not in ans:
                return "open"
            return "proof" if ans[tag] == "ten-double.md" else "linear"
        out.writerow([key, z["status"], flag("single"), flag("double"), int(len(ans) == 2)])
        for part in ("all", z["status"]):
            group = key[:3], part
            stats[group, "labels"] += 1
            for tag in ans:
                stats[group, tag] += 1
            stats[group, "both"] += int(len(ans) == 2)
    for group in DIGESTS:
        for part in ("all", "priority", "provisional"):
            print(group, part, *(f"{tag}={stats[(group,part),tag]}"
                                 for tag in ("labels", "single", "double", "both")))
    return stream.getvalue()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--cases", type=Path)
    ap.add_argument("--rebuild", type=Path, help="generate both files in this directory")
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()
    check_low()
    labels = read_cases(args.cases)
    if args.rebuild:
        with ProcessPoolExecutor(max_workers=args.jobs) as pool:
            proofs = {k: a for k, a in pool.map(classify, labels,
                                                chunksize=12) if a}
        summary = verify(labels, proofs)
        args.rebuild.mkdir(parents=True, exist_ok=True)
        (args.rebuild / "certificates.json").write_text(
            json.dumps(proofs, separators=(",", ":"), sort_keys=True)+"\n", encoding="utf-8")
        (args.rebuild / "coverage.csv").write_bytes(summary.encode())
    else:
        proofs = json.loads((HERE / "certificates.json").read_text(encoding="utf-8"),
                            object_pairs_hook=unique)
        summary = verify(labels, proofs)
        require((HERE / "coverage.csv").read_bytes() == summary.encode(), "coverage mismatch")


if __name__ == "__main__":
    main()
