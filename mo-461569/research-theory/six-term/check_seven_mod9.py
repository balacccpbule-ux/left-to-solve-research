"""Check all necessary seven-term residue cases using the standard library.

Endpoint and adjacent-cross weights reject most tuples before the five
remaining residue loops. No floating-point or symbolic solver is used.
"""

import json
from itertools import product
from pathlib import Path


PAIRS=[(i,j) for i in range(7) for j in range(i,7)]
ENDS=[(1,1),(1,2),(1,7),(2,1),(7,1)]


def positive(r):
    return r%9 or 9


if __name__=="__main__":
    root=Path(__file__).parent
    total_modes=0
    total_cases=0
    for mask in (4,8,12,20,28):
        data=json.loads((root/f"seven-mask-{mask}.json").read_text())
        assert data["complete"]
        bounded=json.loads((root/f"seven-bounded-{mask}.json").read_text())
        assert {tuple(i["groups"]) for i in data["modes"]} == {
            tuple(i["groups"]) for i in bounded["patterns"]}
        for item in data["modes"]:
            groups=[[PAIRS[k] for k in range(28) if group>>k&1] for group in item["groups"]]
            forced=[all(((mask>>i)&1)==((mask>>j)&1) for i,j in group) for group in groups]
            survivors=0
            checked=0
            for a,g in ENDS:
                for b,f in product(range(9),repeat=2):
                    # These four output groups are always distinct and positive.
                    edge=positive(a*a)+positive(2*a*b)+positive(2*f*g)+positive(g*g)
                    if edge>9:
                        continue
                    for c,d,e in product(range(9),repeat=3):
                        checked+=1
                        coeff=[a,b,c,d,e,f,g]
                        coeff=[-value if mask>>i&1 else value for i,value in enumerate(coeff)]
                        lower=0
                        for group,pos in zip(groups,forced):
                            r=sum(coeff[i]*coeff[j]*(1+(i!=j)) for i,j in group)%9
                            lower+=r or (9 if pos else 0)
                            if lower>9:
                                break
                        else:
                            if lower<=9:
                                survivors+=1
            assert survivors==0,(mask,item)
            total_modes+=1
            total_cases+=checked
        print(f"mask={mask}, subspaces={data['nodes']}, residue modes={len(data['modes'])}, excluded")
    print(f"All {total_modes} modes excluded; {total_cases} edge-compatible residue cases checked.")
