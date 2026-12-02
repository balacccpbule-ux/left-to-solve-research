"""Build the self-contained corrected proof against the exact proposed statement."""

import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from urllib.error import URLError
from urllib.request import Request, urlopen


HERE = Path(__file__).resolve().parent
STATEMENT = (
    "https://raw.githubusercontent.com/CydeWeys/open-math-agents/"
    "2b9a3fe09fdf19476aab9f83c8eafd29a51c9eea/statements/oeis-a334279.lean",
    "https://api.github.com/repos/CydeWeys/open-math-agents/git/blobs/a8ba82f31a6384273b05a5fa15f8bc6795953d3d",
    "ae29e015ab183f3dc715c014bb9c3ce26a464d546d72edc91866b6ca7da5de81",
)
EXPANSION = (
    "https://raw.githubusercontent.com/Dugongue/open-math-agents/"
    "c9bff27450ca3b4dfa769501421179ee03551ec1/proofs/oeis-a334279.lean",
    "https://api.github.com/repos/Dugongue/open-math-agents/git/blobs/b6593898e27fe1e571377d67dece0b61ae169638",
    "be085ed3a4314bcfcb0833dcdb6e990dae2f61c1a9e9ebbde721eedd40ace853",
)


def pinned_source(source, local):
    url, blob_url, expected = source
    if local is None:
        headers = {"User-Agent": "A334279-reproduction/1.0"}
        try:
            with urlopen(Request(url, headers=headers), timeout=30) as response:
                data = response.read()
        except (URLError, TimeoutError):
            with urlopen(Request(blob_url, headers=headers), timeout=30) as response:
                data = base64.b64decode(json.load(response)["content"])
    else:
        data = local.read_bytes()
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f"Unexpected SHA-256 for {local or url}")
    return data


def submission_source(expansion):
    # The old disproof concerns the opposite sign. Keep its reusable graph lemmas.
    graph, delimiter, _ = expansion.partition("\ntheorem OMA.disproof :")
    if not delimiter:
        raise ValueError("Missing boundary between graph lemmas and sign disproof")
    attribution = (
        "/- The initial graph-coloring expansion, uniqueness lemma and signed\n"
        "next-to-leading coefficient are from Dugongue's PR 53438 (Apache-2.0),\n"
        "https://github.com/lefttosolve2/open-math-agents/pull/53438.\n"
        "The remaining proofs are from the A334279 project directory. -/\n"
    )
    parts = [attribution, graph]
    for module in ("Quadruples", "Chromatic", "Corrected"):
        lines = (HERE / (module + ".lean")).read_text(encoding="utf-8").splitlines()
        while lines and lines[0].startswith("import "):
            lines.pop(0)
        parts.append("\n".join(lines))
    parts.append("theorem OMA.solution : type_of% @OMA.S_oeis_a334279.main := CrossPolytope.corrected\n")
    return "\n\n".join(parts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--statement", type=Path, help="local copy of PR 132684's statement")
    parser.add_argument("--expansion", type=Path, help="local copy of PR 53438's proof")
    parser.add_argument("--emit", type=Path, help="save the checked, single-file proof")
    args = parser.parse_args()
    statement = pinned_source(STATEMENT, args.statement)
    expansion = pinned_source(EXPANSION, args.expansion).decode("utf-8")
    proof = submission_source(expansion)
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version, flush=True)
    if "version 4.33.1," not in version:
        raise RuntimeError("Use Lean 4.33.1 and its corresponding Mathlib")

    # Lake can return relative paths. Preserve them before changing directory.
    inherited = [str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    with TemporaryDirectory(prefix="cross-polytope-") as name:
        root = Path(name)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([name] + inherited))
        modules = root / "OMAStatements"
        modules.mkdir()
        (modules / "S_oeis_a334279.lean").write_bytes(statement)
        (root / "Proof.lean").write_text(proof, encoding="utf-8")
        for stem in ("OMAStatements/S_oeis_a334279", "Proof"):
            subprocess.run(["lean", "-o", stem+".olean", stem+".lean"], cwd=root, env=env, check=True)
        names = ("CrossPolytope.odd_quadruples", "CrossPolytope.third_highest",
                 "CrossPolytope.linear_coefficient", "CrossPolytope.corrected", "OMA.solution")
        (root / "Audit.lean").write_text(
            "import Proof\n" + "".join("#print axioms " + n + "\n" for n in names), encoding="utf-8")
        audit = subprocess.check_output(["lean", "Audit.lean"], cwd=root, env=env, text=True)
        print(audit, end="")
        for theorem in names:
            expected = f"'{theorem}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if expected not in audit.splitlines():
                raise RuntimeError(f"Unexpected kernel axiom report for {theorem}")
    if args.emit:
        args.emit.write_text(proof, encoding="utf-8")


if __name__ == "__main__":
    main()
