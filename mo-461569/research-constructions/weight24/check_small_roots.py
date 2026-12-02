"""Compare both GMP trees with direct enumeration of all roots below one million."""

from pathlib import Path
import subprocess


if __name__ == "__main__":
    directory=Path(__file__).parent
    executable=next((directory/name for name in ("search_weight_fast.exe","search_weight","search_weight.exe")
                     if (directory/name).is_file()),None)
    if executable is None:
        raise SystemExit("Build search_weight_gmp.cpp as search_weight before running this check")
    expected={}
    for n in range(1,10**6):
        if n%10 and sum(map(int,str(n*n)))==9:
            expected.setdefault(sum(map(int,str(n))),set()).add(n)
    for weight, roots in sorted(expected.items()):
        found=set()
        for side in ("hi","lo"):
            result=subprocess.run([str(executable),str(weight),"6",side,"0","1"],
                                  check=True,capture_output=True,text=True)
            branch={int(line) for line in result.stdout.splitlines() if line.strip().isdigit()}
            assert not found.intersection(branch)
            found.update(branch)
        assert found==roots,(weight,sorted(found),sorted(roots))
        print(f"weight={weight} roots={len(roots)} verified")
    print("all 49 normalized roots below one million matched")
