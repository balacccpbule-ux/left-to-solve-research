"""Rebuild a supplied reduction and check the exact card and its dependencies in Lean."""
from pathlib import Path
import argparse
import hashlib
import os
import subprocess
import tempfile
import sys

def verify(project, lake, statement, reduction, output):
    source_bytes = statement.read_bytes().replace(b"\r\n", b"\n")
    git_blob = hashlib.sha1(b"blob " + str(len(source_bytes)).encode("ascii") + b"\0" + source_bytes)
    print("Official statement Git blob:", git_blob.hexdigest(), flush=True)
    lib = output.resolve()
    for directory in ("OMAStatements", "OMAReductions"):
        (lib / directory).mkdir(parents=True, exist_ok=True)
    env = os.environ.copy()
    env["PATH"] = str(lake.parent) + os.pathsep + env["PATH"]
    probe = subprocess.run(
        [str(lake), "env", sys.executable, "-X", "utf8", "-c",
         'import os; print(os.environ["LEAN_PATH"])'],
        cwd=project, env=env, capture_output=True, encoding="utf-8", check=True,
    )
    env["LEAN_PATH"] = str(lib) + os.pathsep + probe.stdout.strip()
    lean = lake.parent / ("lean.exe" if os.name == "nt" else "lean")

    def run(*args):
        subprocess.run([str(lean), "--root=" + str(lib), *map(str, args)],
                       cwd=project, env=env, check=True)

    for source, module in [(statement, "OMAStatements/S_oeis_a290268"),
                           (reduction, "OMAReductions/R_oeis_a290268_R1")]:
        dest = (lib / module).with_suffix(".lean")
        dest.write_bytes(source.read_bytes())
        print("Checking", module, flush=True)
        run("-o", dest.with_suffix(".olean"), dest)
    audit = lib / "AuditA290268.lean"
    audit.write_text(
        "import OMAReductions.R_oeis_a290268_R1\n"
        "#check (OMA.R_oeis_a290268_R1.main : OMA.R_oeis_a290268_R1.H1 → "
        "OMA.R_oeis_a290268_R1.H2 → type_of% @OMA.S_oeis_a290268.main)\n"
        "#print axioms A290268Kernel.falling_difference_identity\n"
        "#print axioms A290268Kernel.prescribed_holes\n"
        "#print axioms OMA.R_oeis_a290268_R1.term_count_upper_bound\n"
        "#print axioms OMA.R_oeis_a290268_R1.main\n", encoding="utf-8")
    run(audit)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, required=True, help="Prepared pinned Mathlib project")
    parser.add_argument("--lake", type=Path, required=True, help="Lean 4.33.1 Lake executable")
    parser.add_argument("--statement", type=Path, required=True, help="Official A290268 Lean statement")
    parser.add_argument("--reduction", type=Path, default=Path(__file__).resolve().parents[1] /
                        "reductions/oeis-a290268.R1.lean")
    parser.add_argument("--output", type=Path, help="Fresh or private working directory")
    args = parser.parse_args()
    if args.output:
        verify(args.project.resolve(), args.lake.resolve(), args.statement.resolve(),
               args.reduction.resolve(), args.output)
    else:
        with tempfile.TemporaryDirectory() as temp:
            verify(args.project.resolve(), args.lake.resolve(), args.statement.resolve(),
                   args.reduction.resolve(), Path(temp))

