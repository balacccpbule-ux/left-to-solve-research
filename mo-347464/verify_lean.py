"""Compile the exact upstream statement, replay the reduction, and audit its axioms."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess

NS = "OMA.R_mo_347464_R2"
THEOREMS = ("main", "factor_iff", "gap_iff", "reconstruct", "signed_additive", "additive_primitive")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
STATEMENT_SHA = "d0ace89d2f37e883787785e29b7ff3dd4952b0eb"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("bin", "project", "statement", "work"):
        parser.add_argument("--" + flag, type=Path, required=True)
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(exist_ok=True, parents=True)
    source = Path(__file__).resolve().parents[1] / "reductions/mo-347464.R2.lean"
    statement = args.statement.read_bytes().replace(b"\r\n", b"\n")
    blob = b"blob " + str(len(statement)).encode() + b"\0" + statement
    if hashlib.sha1(blob).hexdigest() != STATEMENT_SHA:
        raise ValueError("upstream statement differs from the reviewed Git blob")
    statements = work / "OMAStatements"
    statements.mkdir(exist_ok=True)
    (statements / "S_mo_347464.lean").write_bytes(statement)
    shutil.copyfile(source, work / "Mo347464Reduction.lean")
    bindir = args.bin.resolve()
    project = args.project.resolve()
    paths = [work, project / ".lake/build/lib/lean"]
    paths += sorted((project / ".lake/packages").glob("*/.lake/build/lib/lean"))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))

    def run(exe, *arguments):
        suffix = ".exe" if os.name == "nt" else ""
        result = subprocess.run([bindir / (exe + suffix), *arguments], cwd=work, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        return result.stdout

    run("lean", "--version")
    run("lean", "-o", "OMAStatements/S_mo_347464.olean", "OMAStatements/S_mo_347464.lean")
    run("lean", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-o",
        "Mo347464Reduction.olean", "Mo347464Reduction.lean")
    run("leanchecker", "-v", "Mo347464Reduction")
    lines = ["import Mo347464Reduction",
             f"example : {NS}.H1 → {NS}.H2 → type_of% @OMA.S_mo_347464.main := {NS}.main"]
    lines += [f"#print axioms {NS}.{name}" for name in THEOREMS]
    (work / "Audit.lean").write_text("\n".join(lines) + "\n", encoding="utf-8")
    log = run("lean", "-DautoImplicit=false", "Audit.lean")
    for name in THEOREMS:
        pattern = "'" + re.escape(NS + "." + name) + r"' depends on axioms: \[([^\]]*)\]"
        match = re.search(pattern, log)
        if not match or set(x.strip() for x in match[1].split(",")) - ALLOWED:
            raise RuntimeError(f"missing or unexpected axiom report for {name}")
    print("Checked the catalogue target, replayed the reduction, and audited all six theorems.")


if __name__ == "__main__":
    main()
