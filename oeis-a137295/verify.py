"""Check the A137295 reduction with a preinstalled Lean/Mathlib project."""

import argparse
import hashlib
import json
import os
import re
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("statement", type=Path, help="upstream statements/oeis-a137295.lean")
    parser.add_argument("project", type=Path, help="pinned formal-conjectures checkout with Mathlib")
    parser.add_argument("--lake", default="lake", help="Lake for Lean 4.33.1")
    parser.add_argument("--work", type=Path, help="parent directory for temporary compilation")
    args = parser.parse_args()
    source = args.statement.read_text(encoding="utf-8")
    digest = hashlib.sha256(source.encode("utf-8")).hexdigest()
    if digest != "2eab15f432b4f9f14a1cc6b80c9078ef470010b7815e6539473520665a2074f3":
        raise SystemExit("The statement differs from the checked upstream version.")
    reduction = Path(__file__).resolve().parents[1] / "reductions/oeis-a137295.R1.lean"
    names = ["winning_iff", "even_wins", "odd_wins_iff", "main", "finite_iff_coverage"]
    namespace = "OMA.R_oeis_a137295_R1."
    with tempfile.TemporaryDirectory(dir=args.work) as tmp:
        work = Path(tmp).resolve()
        module = work / "OMAStatements/S_oeis_a137295.lean"
        module.parent.mkdir()
        module.write_text(source, encoding="utf-8")
        audit = work / "Audit.lean"
        audit.write_text(reduction.read_text(encoding="utf-8") + "\n" +
                         "\n".join("#print axioms " + namespace + name for name in names) + "\n",
                         encoding="utf-8")
        # Load exactly the pinned project's environment. Put our fresh statement
        # before any cached OMAStatements namespace in that environment.
        probe = ("import json,os,shutil; "
                 "print(json.dumps([shutil.which('lean'), os.environ['LEAN_PATH'], os.environ['PATH']]))")
        lean_bin, search, path = json.loads(subprocess.check_output(
            [args.lake, "env", sys.executable, "-c", probe],
            cwd=args.project, encoding="utf-8"))
        env = {**os.environ, "PATH": path, "LEAN_PATH": str(work) + os.pathsep + search}

        def lean(*args_lean):
            return subprocess.check_output([lean_bin, *args_lean], cwd=work, env=env,
                                           encoding="utf-8", stderr=subprocess.STDOUT)
        version = lean("--version")
        if "version 4.33.1," not in version:
            raise SystemExit("Expected Lean 4.33.1, got " + version.strip())
        print(version.strip(), flush=True)
        for source_file, options in [(module, ["-o", str(module.with_suffix(".olean"))]),
                                     (audit, [])]:
            try:
                result = lean("-j2", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                              "-R", str(work), *options, str(source_file))
            except subprocess.CalledProcessError as error:
                raise SystemExit(error.output) from error
            print(result, end="", flush=True)
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        for name in names:
            match = re.search(re.escape("'" + namespace + name + "'") +
                              r"\s+depends on axioms:\s*\[([^\]]*)\]", result)
            if match is None or not {x.strip() for x in match[1].split(",")} <= allowed:
                raise SystemExit("Unexpected or missing axiom report for " + name)


if __name__ == "__main__":
    main()
