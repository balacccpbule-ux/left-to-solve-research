"""Independent residue table for the signed-five-term polynomial lemma."""

from itertools import product


if __name__ == "__main__":
    forced_positive = {0,1,4,7,8}
    endpoints = [(1,1),(1,2),(1,7),(2,1),(7,1)]
    minima = []
    checked = 0
    for a,e in endpoints:
        best = 100
        for b,c,d in product(range(9),repeat=3):
            p = [a,b,-c,d,e]
            square = [sum(p[i]*p[k-i] for i in range(5) if 0<=k-i<5)
                      for k in range(9)]
            lower = sum((q%9 or 9) if k in forced_positive else q%9
                        for k,q in enumerate(square))
            best = min(best,lower)
            checked += 1
        minima.append(best)
    assert minima == [10,16,18,16,18]
    print(f"{checked} residue tuples checked; minima {minima}")
