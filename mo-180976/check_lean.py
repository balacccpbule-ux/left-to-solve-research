"""Run under 'lake env python' in a Lean 4.33.1 / Mathlib v4.33.1 project."""
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory


def main():
    source = Path(__file__).resolve().parent
    inherited = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    print(subprocess.check_output(["lean", "--version"], text=True).strip(), flush=True)
    with TemporaryDirectory(prefix="cofactor-") as tmp:
        root = Path(tmp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp] + inherited))
        (root / "OMAStatements").mkdir()
        files = [("statements/mo-180976.lean", "OMAStatements/S_mo_180976"),
                 ("proofs/mo-180976.lean", "Proof")]
        for original, module in files:
            shutil.copyfile(source / original, root / (module + ".lean"))
            subprocess.run(["lean", "-o", module + ".olean", module + ".lean"], cwd=root, env=env, check=True)
        (root / "Audit.lean").write_text("import Proof\n#print axioms OMA.solution\n", encoding="utf-8")
        audit = subprocess.check_output(["lean", "Audit.lean"], cwd=root, env=env, text=True)
        print(audit, end="")
        expected = "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if expected not in audit.splitlines():
            raise RuntimeError("Unexpected axiom report")


if __name__ == "__main__":
    main()
