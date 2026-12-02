"""Reproduce the six-term sign-pattern and modulo-nine exclusion.

Only Python's standard library is required. Use --bound 80 for the complete
support-representative calculation. The C++ program implements the same finite
support calculation independently with bit masks and fixed arrays.
"""

import argparse
import json
from itertools import combinations, product
from pathlib import Path


PAIRS = [(i,j) for i in range(6) for j in range(i,6)]
ENDS = [(1,1),(1,2),(1,7),(2,1),(7,1)]


def possible_pattern(support, negative_indices):
    grouped = {}
    for k,(i,j) in enumerate(PAIRS):
        grouped.setdefault(support[i]+support[j], []).append(k)
    positive_groups = 0
    result = []
    for indices in grouped.values():
        signs = [(i in negative_indices) == (j in negative_indices)
                 for i,j in (PAIRS[k] for k in indices)]
        if not any(signs):
            return None
        positive_groups += all(signs)
        result.append(sum(1<<k for k in indices))
    if positive_groups > 9:
        return None
    return tuple(sorted(result))


def enumerate_modes(bound):
    one, two = {}, {}
    one_count = two_count = 0
    # A negative third coefficient forces its exponent to be twice the second.
    for u in range(1,(bound-3)//2+1):
        for p,q,r in combinations(range(2*u+1,bound+1),3):
            support = (0,u,2*u,p,q,r)
            one_count += 1
            pattern = possible_pattern(support,{2})
            if pattern is not None:
                one.setdefault(pattern,support)
        # With the fourth coefficient negative too, the latest negative term
        # forces e3+e5=2*e4.
        for p,q in combinations(range(2*u+1,bound),2):
            r = 2*q-p
            if r > bound:
                continue
            support = (0,u,2*u,p,q,r)
            two_count += 1
            pattern = possible_pattern(support,{2,3})
            if pattern is not None:
                two.setdefault(pattern,support)
    return one,two,one_count,two_count


def weight_minima(pattern):
    groups = [[PAIRS[k] for k in range(21) if mask>>k&1] for mask in pattern]
    forced = [all((i==2)==(j==2) for i,j in group) for group in groups]
    minima = []
    for a,f in ENDS:
        best = 100
        for b,c,d,e in product(range(9),repeat=4):
            coeff = [a,b,-c,d,e,f]
            total = 0
            for group,positive in zip(groups,forced):
                residue = sum(coeff[i]*coeff[j]*(1+(i!=j)) for i,j in group)%9
                total += residue or (9 if positive else 0)
            best = min(best,total)
        minima.append(best)
    return minima


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bound",type=int,default=80)
    args = parser.parse_args()
    one,two,n_one,n_two = enumerate_modes(args.bound)
    if args.bound == 80:
        assert (n_one,n_two) == (770640,19760)
        assert len(one) == 4 and len(two) == 0
        root = Path(__file__).parent
        cpp = json.loads((root/"one-negative-patterns.json").read_text())
        assert {tuple(item["groups"]) for item in cpp["patterns"]} == set(one)
        cpp = json.loads((root/"two-negative-patterns.json").read_text())
        assert {tuple(item["groups"]) for item in cpp["patterns"]} == set(two)
    result = []
    for pattern,support in one.items():
        minima = weight_minima(pattern)
        assert min(minima)>9
        result.append({"support":support,"groups":pattern,"minima":minima})
    print(f"bound={args.bound}; single-negative supports={n_one}, modes={len(one)}")
    print(f"double-negative supports={n_two}, modes={len(two)}")
    for item in sorted(result,key=lambda x:x["support"]):
        print(item["support"],item["minima"])
