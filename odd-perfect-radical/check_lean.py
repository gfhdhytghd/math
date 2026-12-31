"""Recompile each independent Lean file in the current mathlib environment."""
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SAFE = {"propext", "Quot.sound", "Classical.choice"}
PRINT = re.compile(r"^#print axioms ([A-Za-z0-9_.]+)$", re.M)
AXIOMS = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", re.M)


def main():
    version = subprocess.check_output(["lean", "--version"], text=True)
    print(version.strip())
    if "version 4.36.0," not in version:
        raise RuntimeError("Use the repository's lean-toolchain")
    seen = set()
    files = sorted((HERE / "lean").glob("*.lean"))
    if not files:
        raise ValueError("no Lean sources")
    with tempfile.TemporaryDirectory() as tmp:
        for src in files:
            print(src.name)
            code = src.read_text(encoding="utf-8")
            expected = PRINT.findall(code)
            if not expected or len(set(expected)) != len(expected):
                raise ValueError("absent or duplicate axiom audit")
            result = subprocess.run(
                ["lean", "-DwarningAsError=true", "--root=" + str(src.parent),
                 "-o", str(Path(tmp) / (src.stem + ".olean")), str(src)],
                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            print(result.stdout, end="")
            result.check_returncode()
            reports = AXIOMS.findall(result.stdout)
            if len(reports) != len(expected) or any(
                name != symbol and not name.endswith("." + symbol)
                for (name, _), symbol in zip(reports, expected)
            ):
                raise ValueError(f"{src.name}: incomplete axiom audit")
            for name, axioms in reports:
                if name in seen or not set(axioms.split(", ")) <= SAFE:
                    raise ValueError(f"{name}: unexpected axioms")
                seen.add(name)
    print(f"Verified {len(files)} files and audited {len(seen)} declarations.")


if __name__ == "__main__":
    main()
