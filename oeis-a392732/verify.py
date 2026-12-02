"""Compile the reduction and audit each theorem with the pinned Mathlib installation."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent
NAMESPACE = "OMA.R_oeis_a392732_R2"
STATEMENT_HASH = "afe01369564938097e5dec0c8a785f9c0f5ca3980e19bb087b23ecd079446911"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(args, project, env):
    result = subprocess.run(args, cwd=project, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if result.returncode:
        raise SystemExit(result.stdout or f"exit {result.returncode}: {args[0]}")
    return result.stdout


def verify(args):
    project = args.mathlib_project.resolve()
    env = dict(os.environ, PYTHONUTF8="1")
    if Path(args.lake).is_file():
        env["PATH"] = str(Path(args.lake).resolve().parent) + os.pathsep + env["PATH"]
    lean = run([args.lake, "env", sys.executable, "-c",
                "import shutil; print(shutil.which('lean'))"], project, env).strip()
    lean_path = run([args.lake, "env", sys.executable, "-c",
                     "import os; print(os.environ['LEAN_PATH'])"], project, env).strip()
    print(run([lean, "--version"], project, env).strip(), flush=True)
    st = args.statement.read_text(encoding="utf-8")
    if hashlib.sha256(st.encode()).hexdigest() != STATEMENT_HASH:
        raise SystemExit("The upstream statement differs from the checked revision.")
    with TemporaryDirectory(dir=args.scratch_dir or project.parent) as tmp:
        work = Path(tmp)
        module = work / "OMAStatements" / "S_oeis_a392732.lean"
        module.parent.mkdir()
        module.write_text(st, encoding="utf-8")
        env["LEAN_PATH"] = str(work) + os.pathsep + lean_path
        opts = [lean, "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
        run(opts + [f"--root={work.as_posix()}", "-o", module.with_suffix(".olean").as_posix(),
                    module.as_posix()], project, env)
        for name, prefix, theorems in [
            ("oeis-a392732.R2.lean", NAMESPACE,
             ["order_signed_three", "tri_no_collision", "separates_at_four", "tail_period",
              "exact_progression", "infinite_values", "main"]),
            ("Collision.lean", "TriangularDiscriminator",
             ["shifted_gap", "interior_bound", "progression", "five_divisors"]),
        ]:
            source = (ROOT / name).read_text(encoding="utf-8")
            if prefix == NAMESPACE:
                source += (f"\nexample : {prefix}.H1 → {prefix}.H2 → {prefix}.H3 → "
                           f"type_of% @OMA.S_oeis_a392732.main := {prefix}.main\n")
            for thm in theorems:
                source += f"\n#print axioms {prefix}.{thm}\n"
            audit = work / "Audit.lean"
            audit.write_text(source, encoding="utf-8")
            output = run(opts + [str(audit)], project, env)
            for thm in theorems:
                label = f"{prefix}.{thm}"
                match = re.search(r"'" + re.escape(label) + r"' depends on axioms:\s*\[([^\]]*)\]", output)
                if match:
                    axioms = {s.strip() for s in match[1].split(",") if s.strip()}
                elif f"'{label}' does not depend on any axioms" in output:
                    axioms = set()
                else:
                    raise SystemExit(f"Missing axiom report for {label}\n{output}")
                if axioms - ALLOWED:
                    raise SystemExit(f"{label}: unexpected axioms {axioms - ALLOWED}")
                print(f"{label}: {', '.join(sorted(axioms)) or 'none'}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib-project", type=Path, required=True)
    parser.add_argument("--statement", type=Path, required=True)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--scratch-dir", type=Path, help="existing directory for temporary Lean files")
    verify(parser.parse_args())
