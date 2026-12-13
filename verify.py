"""Check archived Lean sources. Does not download dependencies or compile Lean."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
SNAPSHOT = "585490d3b2685af7c4e47cdafb176aa996d10b73"
PROJECTS = {
    "chowla-uniform-shifts": "ChowlaLiouvilleUniformShifts",
    "elliott-short-intervals": "Anon03Single",
    "linnik-two-powers": "LinnikDoublePowerTwoThirdsSupport",
    "mixed-power-rarity": "AlpogeResearchMixedPowerRarity",
}


def check(folder, name, upstream):
    base = ROOT / folder
    manifest = json.loads((base / "verification.json").read_text(encoding="utf-8"))
    hashes = manifest["source_sha256"]
    entry = f"lean/Conjectures/Goldbach/{name}"
    if manifest["theorem"] != f"Conjectures.Goldbach.{name}" or entry + ".lean" not in hashes:
        raise ValueError(f"{folder}: unexpected theorem or missing entry point")
    if manifest["official_ci"]["modules"] != len(hashes):
        raise ValueError(f"{folder}: module count mismatch")

    paths = {p.relative_to(base).as_posix() for p in base.rglob("*.lean")}
    if paths != set(hashes):
        raise ValueError(f"{folder}: file list mismatch: {sorted(paths ^ set(hashes))}")

    if upstream:
        def git(*args):
            return subprocess.check_output(["git", "-C", upstream, *args])

        listing = git("ls-tree", "-r", "--name-only", SNAPSHOT, "--", entry + ".lean", entry + "/")
        if set(listing.decode().splitlines()) != paths:
            raise ValueError(f"{folder}: upstream file list mismatch")

    for rel in sorted(paths):
        source = (base / rel).read_bytes()
        if hashlib.sha256(source).hexdigest() != hashes[rel]:
            raise ValueError(f"{folder}/{rel}: SHA-256 mismatch")
        if upstream and git("cat-file", "blob", f"{SNAPSHOT}:{rel}") != source:
            raise ValueError(f"{folder}/{rel}: upstream contents differ")
    print(f"OK  {folder}  ({len(paths)} files)")
    return len(paths)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, help="Local goldbach-proofs repository")
    args = parser.parse_args()
    total = sum(check(folder, name, args.upstream) for folder, name in PROJECTS.items())
    mode = "SHA-256 and upstream snapshot" if args.upstream else "SHA-256"
    print(f"Verified {total} Lean files against {mode}.")


if __name__ == "__main__":
    try:
        main()
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as exc:
        sys.exit(f"Verification failed: {exc}")
