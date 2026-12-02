"""Compile this batch in an empty module directory and audit printed Lean axioms."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile


MODULES = (
    "Commutator", "TwoProjections", "RankOnePowers", "TraceIncrement",
    "SphericalVariance", "MomentFlow", "MomentStability",
)
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", required=True, type=Path)
    parser.add_argument("--mathlib", required=True, type=Path)
    parser.add_argument("--work", type=Path, help="parent for temporary compiled modules")
    args = parser.parse_args()
    lake = args.lake.resolve(strict=True)
    mathlib = args.mathlib.resolve(strict=True)
    source = Path(__file__).resolve().parent / "lean"
    env = os.environ.copy()
    env["PATH"] = str(lake.parent) + os.pathsep + env["PATH"]
    with tempfile.TemporaryDirectory(prefix="mo485413-", dir=args.work) as temporary:
        env["LEAN_PATH"] = temporary
        def run(*flags):
            result = subprocess.run(
                [str(lake), "env", "lean", *map(str, flags)], cwd=mathlib,
                env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                encoding="utf-8", errors="replace",
            )
            print(result.stdout, end="", flush=True)
            result.check_returncode()
            return result.stdout
        run("--version")
        count = 0
        for name in MODULES:
            print(f"\n{name}.lean", flush=True)
            output = run(f"--root={source}", "-o", Path(temporary) / f"{name}.olean",
                         source / f"{name}.lean")
            audits = re.findall(r"depends on axioms: \[([^\]]*)\]", output)
            if not audits:
                raise RuntimeError(f"{name}: missing axiom reports")
            for axioms in audits:
                extra = {a.strip() for a in axioms.split(",") if a.strip()} - STANDARD_AXIOMS
                if extra:
                    raise RuntimeError(f"{name}: unexpected axioms {sorted(extra)}")
            count += len(audits)
        print(f"Verified {len(MODULES)} modules and {count} axiom reports.")


if __name__ == "__main__":
    main()
