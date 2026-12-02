"""Run with Python 3.9+, the pinned Mathlib cache, and the official problem data.

    python mo-224253/verify.py FORMAL_CONJECTURES OPEN_MATH_AGENTS [--lean LEAN]

OPEN_MATH_AGENTS must contain tools/lint.py, data/ and statements/mo-224253.lean.
The working proof and its parent are compiled in a fresh temporary directory.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
PROOF = Path("reductions/mo-224253.R1.lean")
PARENT = Path("statements/mo-224253.lean")
FC_REV = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_REV = "0df444a360eaa60ab8c11dca51a86af692955474"
PARENT_HASH = "e8f633ba9e91fcfc88493a1dbd935f331478ae1bbbaf659bfe570c4cddcc64ec"
NAMESPACE = "OMA.R_mo_224253_R1"
AUDITS = ["coefficient_pos", "eulerLog_leading", "saddle_leading", "main"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def output(args, cwd, env=None):
    proc = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if proc.returncode:
        sys.exit(proc.stdout)
    return proc.stdout.strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("formal_conjectures", type=Path)
    parser.add_argument("open_math_agents", type=Path)
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    fc = args.formal_conjectures.resolve()
    oma = args.open_math_agents.resolve()
    packages = fc / ".lake/packages"
    for directory, expected in [(fc, FC_REV), (packages / "mathlib", MATHLIB_REV)]:
        if output(["git", "rev-parse", "HEAD"], directory) != expected:
            sys.exit(f"Unexpected revision in {directory}. Expected {expected}")
    parent = (oma / PARENT).read_bytes().replace(b"\r\n", b"\n")
    if hashlib.sha256(parent).hexdigest() != PARENT_HASH:
        sys.exit("The upstream statement differs from the audited statement.")
    env = os.environ.copy()
    env["PYTHONIOENCODING"] = "utf-8"
    lean = shutil.which(args.lean)
    if not lean:
        sys.exit("Lean executable unavailable. Pass --lean with the 4.33.1 executable.")
    version = output([lean, "--version"], fc)
    if "version 4.33.1," not in version:
        sys.exit(f"Expected Lean 4.33.1, found {version}")
    print(version)
    with tempfile.TemporaryDirectory(dir=os.getenv("TMPDIR")) as name:
        work = Path(name)
        for path in (PARENT, PROOF):
            (work / path).parent.mkdir(parents=True, exist_ok=True)
        (work / PARENT).write_bytes(parent)
        shutil.copyfile(ROOT / PROOF, work / PROOF)
        lint = json.loads(output([sys.executable, "-X", "utf8", "-I", str(oma / "tools/lint.py"),
                                  str(PROOF), str(oma / "data/catalog.json")], work, env))
        if not lint["ok"] or lint["prerequisite"] != PARENT.as_posix():
            sys.exit(str(lint))
        print("Upstream reduction lint passed.")
        libs = [work, fc / ".lake/build/lib/lean"] + [
            p / ".lake/build/lib/lean" for p in sorted(packages.iterdir()) if p.is_dir()]
        env["LEAN_PATH"] = os.pathsep.join(map(str, libs))
        module = Path("OMAStatements/S_mo_224253")
        (work / module).parent.mkdir()
        (work / module.with_suffix(".lean")).write_bytes(parent)
        flags = [lean, "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
        output([*flags, "-o", module.with_suffix(".olean").as_posix(), module.with_suffix(".lean").as_posix()],
               work, env)
        guard = f"example : {NAMESPACE}.H1 → {NAMESPACE}.H2 → {NAMESPACE}.H3 → " \
                f"type_of% @OMA.S_mo_224253.main := {NAMESPACE}.main"
        audit = (work / PROOF).read_text(encoding="utf-8") + "\n" + guard + "\n"
        audit += "\n".join(f"#print axioms {NAMESPACE}.{decl}" for decl in AUDITS)
        (work / "Audit.lean").write_text(audit + "\n", encoding="utf-8")
        log = output([*flags, "-o", "Audit.olean", "Audit.lean"], work, env)
        for decl in AUDITS:
            match = re.search(r"'" + re.escape(f"{NAMESPACE}.{decl}") +
                              r"' depends on axioms: \[([^\]]*)\]", log)
            if not match or not set(match[1].split(", ")).issubset(ALLOWED):
                sys.exit(f"Unexpected axiom report for {decl}\n{log}")
        print(log)


if __name__ == "__main__":
    main()
