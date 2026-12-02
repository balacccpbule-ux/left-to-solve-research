"""Compile the A331404 modules in dependency order and audit their printed axioms."""

import argparse
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path


SOURCE = Path(__file__).resolve().parent / "lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def compile_modules(project, lake, scratch, targets):
    sources = {file.stem: file for file in SOURCE.glob("*.lean")}
    requested = [path.stem for path in targets] or sorted(sources)
    built = set()
    env = os.environ.copy()
    env["PATH"] = str(lake.parent) + os.pathsep + env["PATH"]
    env["LEAN_PATH"] = str(scratch)

    def build(name):
        if name in built:
            return
        source = sources[name]
        contents = source.read_text(encoding="utf-8-sig")
        for dependency in re.findall(r"^import (\w+)\s*$", contents, re.MULTILINE):
            if dependency in sources:
                build(dependency)
        command = [str(lake), "env", "lean", f"--root={SOURCE}",
                   "-o", str(scratch / (name + ".olean")), str(source)]
        print(f"Checking {name}", flush=True)
        result = subprocess.run(command, cwd=project, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True, encoding="utf-8")
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        if "declaration uses 'sorry'" in result.stdout:
            raise ValueError(f"Unproved declaration in {name}")
        expected = set(re.findall(r"^#print axioms (\S+)", contents, re.MULTILINE))
        audited = set()
        for theorem, names in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", result.stdout):
            axioms = {item.strip() for item in names.split(",") if item.strip()}
            if not axioms <= ALLOWED:
                raise ValueError(f"Unexpected axioms in {theorem}: {axioms - ALLOWED}")
            audited.add(theorem)
        audited.update(re.findall(r"'([^']+)' does not depend on any axioms", result.stdout))
        if not expected <= audited:
            raise ValueError(f"Missing axiom report in {name}: {expected - audited}")
        built.add(name)

    for module in requested:
        build(module)
    print(f"Verified {len(built)} modules.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mathlib_project", type=Path, help="configured Lake project")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--scratch", type=Path, help="parent of a fresh build directory")
    parser.add_argument("--only", type=Path, nargs="+", default=[],
                        help="select one or more modules and their local dependencies")
    args = parser.parse_args()
    executable = shutil.which(args.lake)
    if not executable:
        parser.error("Lake executable not found")
    with tempfile.TemporaryDirectory(prefix="a331404-", dir=args.scratch) as scratch:
        compile_modules(args.mathlib_project.resolve(), Path(executable).resolve(),
                        Path(scratch).resolve(), args.only)


if __name__ == "__main__":
    main()
