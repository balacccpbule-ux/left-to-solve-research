"""Check both exact source versions and all four completed search records."""

import hashlib
import json
from pathlib import Path
import re


if __name__ == "__main__":
    directory=Path(__file__).parent
    record=json.loads((directory/"results.json").read_text(encoding="utf8"))
    for source,digest in record["sources"].items():
        assert hashlib.sha256((directory/source).read_text(encoding="utf8").encode("utf8")).hexdigest()==digest
        print(f"verified source {source}")
    for run in record["runs"]:
        text=(directory/run["log"]).read_text(encoding="utf-8-sig")
        rows=re.findall(r"weight=(\d+) digits=(\d+) side=(hi|lo) rmin=(\d+) nodes=(\d+) hits=(\d+)",text)
        assert len(rows)==1
        w,d,side,rmin,nodes,hits=rows[0]
        assert (int(w),int(d),side,int(rmin),int(nodes),int(hits)) == (
            record["root_digit_sum"],run["digits"],run["side"],run["minimum_nonzero_digits"],
            run["nodes"],len(run["roots"]))
        roots=[int(line) for line in text.splitlines() if line.strip().isdigit()]
        assert roots==run["roots"]
        print(f"verified {run['log']}")
    print("source hashes and all complete run records agree")
