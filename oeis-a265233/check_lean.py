"""Build in a new temporary directory inside the specified Lake environment."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def run(command, **kwargs):
    return subprocess.run(command, check=True, **kwargs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="Lake project with the pinned Mathlib")
    parser.add_argument("--scratch-parent", type=Path, help="parent directory for the isolated build")
    parser.add_argument("--lake", default="lake", help="path to the matching Lake executable")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    lake = shutil.which(args.lake)
    if lake is None:
        parser.error("Lake executable not found")
    # Capture Lake's package paths, using the same Python on Windows and Unix.
    code = "import os,json;print(json.dumps(dict(os.environ)))"
    result = run([lake, "env", sys.executable, "-c", code], cwd=args.project,
                 stdout=subprocess.PIPE, text=True)
    env = json.loads(result.stdout)
    lean = Path(lake).resolve().with_name("lean.exe" if os.name == "nt" else "lean")
    project = args.project.resolve()
    package_paths = [str((project / p).resolve()) for p in
                     env.get("LEAN_PATH","").split(os.pathsep) if p]
    with tempfile.TemporaryDirectory(prefix="a265233-lean-", dir=args.scratch_parent) as tmp:
        env["LEAN_PATH"] = os.pathsep.join([tmp] + package_paths)
        run([lean, "--version"], env=env)
        for module in ("ColumnCount", "ConstantTerm", "FranelRecurrence",
                       "LogTransfer", "LabelledFranel", "RawArray", "RowMajor", "Corrected"):
            print(f"Checking {module}", flush=True)
            shutil.copy2(root / (module+".lean"), Path(tmp) / (module+".lean"))
            run([lean, "-DwarningAsError=true", "-o",
                 module+".olean", module+".lean"], env=env,
                cwd=tmp)

        expected = (
            "A265233.canonical_initial",
            "A265233.canonical_franel",
            "A265233.mathar_corrected",
            "A265233.Transfer.log_transfer",
        )
        audit = Path(tmp) / "Audit.lean"
        audit.write_text("import Corrected\nimport LogTransfer\n" +
                         "".join("#print axioms " + name + "\n" for name in expected),
                         encoding="utf-8")
        report = run([lean, audit.name], cwd=tmp, env=env, text=True,
                     stdout=subprocess.PIPE).stdout
        print(report, end="")
        for name in expected:
            if f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in report.splitlines():
                raise RuntimeError("Unexpected dependency audit for " + name)


if __name__ == "__main__":
    main()
