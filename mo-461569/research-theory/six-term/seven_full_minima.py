"""Optional full minima table. Requires NumPy, uses int64 arithmetic only."""

import json
from itertools import product
from pathlib import Path

import numpy as np


if __name__=="__main__":
    root=Path(__file__).parent
    pairs=[(i,j) for i in range(7) for j in range(i,7)]
    ends=[(1,1),(1,2),(1,7),(2,1),(7,1)]
    values=np.array(list(product(range(9),repeat=5)),dtype=np.int64)
    for mask in (4,8,20):
        data=json.loads((root/f"seven-mask-{mask}.json").read_text())
        results=[[] for _ in data["modes"]]
        for a,g in ends:
            coefficients=np.column_stack((np.full(len(values),a),values,np.full(len(values),g)))
            for i in range(7):
                if mask>>i&1:
                    coefficients[:,i]*=-1
            terms=np.stack([(coefficients[:,i]*coefficients[:,j]*(1+(i!=j)))%9
                            for i,j in pairs],axis=1)
            for item,result in zip(data["modes"],results):
                total=np.zeros(len(values),dtype=np.int64)
                for group in item["groups"]:
                    indices=[i for i in range(28) if group>>i&1]
                    forced=all(((mask>>pairs[k][0])&1)==((mask>>pairs[k][1])&1)
                               for k in indices)
                    residue=terms[:,indices].sum(axis=1)%9
                    total+=np.where((residue==0)&forced,9,residue)
                result.append(int(total.min()))
        assert all(min(row)>9 for row in results)
        print(mask,results)
