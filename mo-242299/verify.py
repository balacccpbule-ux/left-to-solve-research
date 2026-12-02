"""Verify the mo-242299 reduction against the pinned Left to Solve statement."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
UPSTREAM = "3042595c3a91848ffa9ae5f729ff21f826008005"
STATEMENT = "statements/mo-242299.lean"
NAMESPACE = "OMA.R_mo_242299_R2"
THEOREMS = ("index_restrict", "interval_le", "normal_stabilizer", "main")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("oma", "project", "lean-bin", "work"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--catalog", type=Path)
    args = parser.parse_args()
    oma, project, binaries, work = (p.resolve() for p in
                                   (args.oma, args.project, args.lean_bin, args.work))
    work.mkdir(parents=True, exist_ok=True)
    modules = work / "OMAStatements"
    modules.mkdir(exist_ok=True)
    reductions = work / "reductions"
    reductions.mkdir(exist_ok=True)
    (work / "statements").mkdir(exist_ok=True)
    upstream_statement = subprocess.check_output(
        ["git", "-C", oma, "show", f"{UPSTREAM}:{STATEMENT}"])
    (work / STATEMENT).write_bytes(upstream_statement)
    stem = "OMAStatements/S_mo_242299"
    (work / f"{stem}.lean").write_bytes(upstream_statement)
    source = ROOT / "mo-242299.R2.lean"
    staged = reductions / source.name
    shutil.copyfile(source, staged)

    package_dirs = sorted((project / ".lake/packages").iterdir())
    paths = [work, project / ".lake/build/lib/lean"]
    paths.extend(p / ".lake/build/lib/lean" for p in package_dirs if p.is_dir())
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))

    def run(argv):
        result = subprocess.run(argv, cwd=work, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        output = result.stdout.decode("utf-8", errors="replace")
        print(output.rstrip(), flush=True)
        result.check_returncode()
        return output

    extension = ".exe" if os.name == "nt" else ""
    lean = binaries / ("lean" + extension)
    run([lean, "--version"])
    catalog = args.catalog.resolve() if args.catalog else oma / "data/catalog.json"
    lint = run([sys.executable, "-X", "utf8", "-I", oma / "tools/lint.py",
                f"reductions/{source.name}", catalog])
    if not json.loads(lint)["ok"]:
        raise ValueError("Upstream static gate rejected the reduction")
    run([lean, "-o", f"{stem}.olean", f"{stem}.lean"])
    (work / "Restriction.lean").write_bytes(source.read_bytes())
    options = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
    run([lean, *options, "-o", "Restriction.olean", "Restriction.lean"])
    run([binaries / ("leanchecker" + extension), "-v", "Restriction"])
    guard = (f"example : _root_.{NAMESPACE}.H1 → _root_.{NAMESPACE}.H2 → "
             f"type_of% @_root_.OMA.S_mo_242299.main := _root_.{NAMESPACE}.main\n")
    audit = "import Restriction\n" + guard + "".join(
        f"#print axioms {NAMESPACE}.{name}\n" for name in THEOREMS)
    (work / "AxiomAudit.lean").write_text(audit, encoding="utf-8")
    output = run([lean, *options, "AxiomAudit.lean"])
    for name in THEOREMS:
        match = re.search(rf"'{re.escape(NAMESPACE)}\.{name}' depends on axioms: \[([^\]]*)\]",
                          output, flags=re.S)
        if not match or set(map(str.strip, match[1].split(","))) - ALLOWED:
            raise ValueError(f"Incomplete or nonstandard axiom report for {name}")
    print("Source SHA-256", hashlib.sha256(source.read_bytes()).hexdigest(), flush=True)


if __name__ == "__main__":
    main()
