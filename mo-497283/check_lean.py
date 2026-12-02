"""Assemble the general-board theorem or verify it in a fresh build directory."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
MODULES = ("Runs", "RunDP", "Placements", "BoardDP")


def assembled_proof():
    parts = ["import Mathlib\n\n/-! MO 497283: physical rook placements on finite boards.\n"
             "Afires: project initiation and research coordination.\n"
             "Mathematical derivation, formalization and checks: Codex. -/"]
    for module in MODULES:
        text = (HERE / f"{module}.lean").read_text(encoding="utf-8-sig")
        lines = [line for line in text.splitlines()
                 if not line.startswith(("import ", "#print axioms "))]
        parts.append("\n".join(lines).strip())
    return ("\n\n".join(parts) + "\n").encode("utf-8")


def verify(project, lake, scratch, content):
    code = "import json,os;print(json.dumps(dict(os.environ)))"
    original = subprocess.check_output([lake, "env", sys.executable, "-c", code],
                                       cwd=project, text=True)
    env = json.loads(original)
    paths = [str((project / p).resolve()) for p in env.get("LEAN_PATH","").split(os.pathsep) if p]
    lean = lake.with_name("lean.exe" if os.name == "nt" else "lean")
    with TemporaryDirectory(prefix="rook-check-", dir=scratch) as folder:
        tmp = Path(folder)
        env["LEAN_PATH"] = os.pathsep.join([folder] + paths)
        subprocess.run([lean, "--version"], cwd=tmp, env=env, check=True)
        (tmp / "GeneralBoard.lean").write_bytes(content)
        (tmp / "Corridors.lean").write_bytes((HERE / "Corridors.lean").read_bytes())
        (tmp / "Example.lean").write_bytes((HERE / "Example.lean").read_bytes())
        for name in ("GeneralBoard","Corridors","Example"):
            print("Strict compile:", name, flush=True)
            subprocess.run([lean, "-DwarningAsError=true", "-o", name+".olean", name+".lean"],
                           cwd=tmp, env=env, check=True)
        checked = ("GridRooks.rook_coefficient", "CorridorRooks.rookPolynomial_eq",
                   "CorridorRooks.sample_polynomial")
        (tmp / "Audit.lean").write_text("import GeneralBoard\nimport Example\n" +
            "".join(f"#print axioms {name}\n" for name in checked), encoding="utf-8")
        audit = subprocess.check_output([lean,"Audit.lean"],cwd=tmp,env=env,text=True)
        print(audit,end="")
        for name in checked:
            if f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in audit.splitlines():
                raise RuntimeError("Unexpected axiom audit for "+name)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--emit", type=Path, help="write the single-file general-board proof")
    p.add_argument("--project", type=Path, help="existing Lake project with pinned Mathlib")
    p.add_argument("--lake", type=Path, help="Lake executable matching that project")
    p.add_argument("--scratch-parent", type=Path)
    args = p.parse_args()
    if (args.project is None) != (args.lake is None) or not (args.emit or args.project):
        p.error("use --emit and/or the pair --project and --lake")
    content = assembled_proof()
    if args.emit:
        args.emit.write_bytes(content)
    print("GeneralBoard.lean SHA-256", sha256(content).hexdigest(), flush=True)
    if args.project:
        verify(args.project.resolve(), args.lake.resolve(), args.scratch_parent, content)


if __name__ == "__main__":
    main()
