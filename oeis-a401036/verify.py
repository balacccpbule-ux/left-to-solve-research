"""Rebuild the registered parent and proof, replay the proof and audit its axioms."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

TARGET = "oeis-a401036.R1.H1"
PARENT = "OMAReductions/R_oeis_a401036_R1"
PIN = "3042595c3a91848ffa9ae5f729ff21f826008005"
DEPENDENCIES = [
    ("statements/oeis-a401036.lean", "OMAStatements/S_oeis_a401036"),
    ("reductions/oeis-a401036.R1.lean", PARENT),
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("oma", "project", "lean-bin", "work"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--catalog", type=Path)
    args = parser.parse_args()
    work, oma = args.work.resolve(), args.oma.resolve()
    project, binaries = args.project.resolve(), args.lean_bin.resolve()
    work.mkdir(parents=True, exist_ok=True)
    paths = [work, project / ".lake/build/lib/lean"]
    paths.extend(p / ".lake/build/lib/lean" for p in sorted((project / ".lake/packages").iterdir())
                 if p.is_dir())
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))
    extension = ".exe" if os.name == "nt" else ""
    lean = binaries / ("lean" + extension)

    def run(argv):
        result = subprocess.run(argv, cwd=work, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        text = result.stdout.decode("utf-8", errors="replace")
        if text:
            print(text.rstrip(), flush=True)
        result.check_returncode()
        return text

    run([lean, "--version"])
    for path, module in DEPENDENCIES:
        source = subprocess.check_output(["git", "-C", oma, "show", f"{PIN}:{path}"])
        for target in (work / path, work / (module + ".lean")):
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(source)
        run([lean, "-o", module + ".olean", module + ".lean"])
    proof = Path(__file__).resolve().with_name(TARGET + ".lean")
    (work / "proofs").mkdir(exist_ok=True)
    shutil.copyfile(proof, work / "proofs" / proof.name)
    catalog = args.catalog.resolve() if args.catalog else oma / "data/catalog.json"
    lint = run([sys.executable, "-I", "-X", "utf8", oma / "tools/lint.py",
                "proofs/" + proof.name, catalog])
    if not json.loads(lint)["ok"]:
        raise RuntimeError("Upstream lint rejected the proof")

    shutil.copyfile(proof, work / "Submission.lean")
    options = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
    run([lean, *options, "-o", "Submission.olean", "Submission.lean"])
    run([binaries / ("leanchecker" + extension), "-v", "Submission"])

    declarations = ["A401036.coprime_of_ab", "OMA.solution"]
    audit = "import Submission\nexample : _root_.OMA.R_oeis_a401036_R1.H1 := _root_.OMA.solution\n"
    audit += "".join(f"#print axioms {name}\n" for name in declarations)
    (work / "Audit.lean").write_text(audit, encoding="utf-8")
    result = run([lean, *options, "Audit.lean"])
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name in declarations:
        prefix = f"'{name}' depends on axioms: ["
        lines = [line for line in result.splitlines() if line.startswith(prefix) and line.endswith("]")]
        if len(lines) != 1 or set(lines[0][len(prefix):-1].split(", ")) - allowed:
            raise RuntimeError(f"Missing or unexpected axioms for {name}")
    print("Source SHA-256", hashlib.sha256(proof.read_bytes()).hexdigest())


if __name__ == "__main__":
    main()
