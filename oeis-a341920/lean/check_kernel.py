"""Compile the quotient and all counting bridges in a clean directory."""
from argparse import ArgumentParser
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import shutil
import subprocess

ROOT = Path(__file__).resolve().parent
MODULES = [
    ROOT.parent / "audit" / "CountingPrototype.lean",
    *(ROOT / (name + ".lean") for name in (
        "AlgebraBridge", "Coefficients", "TreeCoefficients", "CountingSeries",
        "DiskSeries", "TutteInputs",
    )),
]
THEOREMS = [
    "DiskCount.pentagon_zero", "AlgebraBridge.generating_function_of_tutte",
    "formula_and_recurrence_of_lagrange", "Tree.coeff_tree_pow", "Tree.quartic_forest",
    "Tree.tree_eq", "Tree.formula_of_tutte_series", "DiskCount.coefficient_fillings",
    "DiskCount.series_of_separator", "DiskCount.triangle_series_of_counts",
    "DiskCount.pentagon_series_of_counts", "DiskCount.pentagonConjectures_of_tutte",
]


def verify(project, work, lake):
    with TemporaryDirectory(prefix="pentagon-", dir=work) as tmp:
        dest = Path(tmp).resolve()
        env = os.environ.copy()
        env["LEAN_PATH"] = str(dest) + os.pathsep + env.get("LEAN_PATH", "")
        command = [str(lake), "env", "lean"]
        subprocess.run(command + ["--version"], cwd=project, env=env, check=True)
        for source in MODULES:
            local = dest / source.name
            shutil.copyfile(source, local)
            print("Checking", source.name, flush=True)
            subprocess.run(command + ["-R", str(dest), "-o", str(local.with_suffix(".olean")),
                                      str(local)], cwd=project, env=env, check=True)
        audit = dest / "AxiomReport.lean"
        audit.write_text("import TutteInputs\n" + "".join(
            "#print axioms A341920." + th + "\n" for th in THEOREMS
        ), encoding="utf-8")
        result = subprocess.run(command + ["-R", str(dest), str(audit)], cwd=project,
                                env=env, capture_output=True, check=True, encoding="utf-8")
        print(result.stdout, end="")
        expected = {"propext", "Classical.choice", "Quot.sound"}
        for theorem in THEOREMS:
            prefix = "'A341920." + theorem + "' depends on axioms: ["
            lines = [line for line in result.stdout.splitlines() if line.startswith(prefix)]
            if len(lines) != 1 or not lines[0].endswith("]"):
                raise RuntimeError("Missing or malformed kernel audit for " + theorem)
            if set(lines[0][len(prefix):-1].split(", ")) - expected:
                raise RuntimeError("Unexpected axiom in " + theorem)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path, help="compatible Mathlib Lake project")
    parser.add_argument("--lake", default="lake", help="Lake executable")
    parser.add_argument("--work", type=Path, help="parent of temporary module directory")
    args = parser.parse_args()
    verify(args.project.resolve(), args.work, args.lake)
