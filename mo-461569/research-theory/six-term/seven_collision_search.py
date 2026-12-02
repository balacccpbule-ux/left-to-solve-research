"""Explore seven-term signed squares through forced exponent collisions.

All linear algebra and cone-feasibility decisions use exact integers.
Variables are the six strictly positive consecutive exponent gaps.
"""

import argparse
import json
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm
from pathlib import Path


PAIRS = [(i,j) for i in range(7) for j in range(i,7)]
FORMS = [tuple((i>=r)+(j>=r) for r in range(1,7)) for i,j in PAIRS]


def primitive(row):
    g = 0
    for x in row:
        g = gcd(g,x)
    if not g:
        return tuple(row)
    result = tuple(x//g for x in row)
    if next(x for x in result if x) < 0:
        result = tuple(-x for x in result)
    return result


def add_equation(basis,row):
    row = primitive(row)
    for old in basis:
        p = next(i for i,x in enumerate(old) if x)
        if row[p]:
            row = primitive(tuple(old[p]*x-row[p]*y for x,y in zip(row,old)))
    if not any(row):
        return basis
    p = next(i for i,x in enumerate(row) if x)
    output = []
    for old in basis:
        if old[p]:
            old = primitive(tuple(row[p]*x-old[p]*y for x,y in zip(old,row)))
        output.append(old)
    output.append(row)
    return tuple(sorted(output,key=lambda r:next(i for i,x in enumerate(r) if x)))


def normalize_inequalities(rows):
    # Each row is coefficients followed by a right side; all right sides
    # here are positive. Keep only the strongest identical left side.
    best = {}
    for row in rows:
        g = 0
        for value in row:
            g = gcd(g,value)
        row = tuple(value//g for value in row)
        if not any(row[:-1]):
            return None
        key = row[:-1]
        best[key] = max(best.get(key,0),row[-1])
    return tuple(sorted(a+(b,) for a,b in best.items()))


@lru_cache(maxsize=None)
def feasible_inequalities(rows):
    """Exact Fourier-Motzkin elimination for a*x >= b."""
    if not rows:
        return True
    dim = len(rows[0])-1
    if dim == 0:
        return all(row[-1]<=0 for row in rows)
    choices = []
    for j in range(dim):
        positive = [row for row in rows if row[j]>0]
        negative = [row for row in rows if row[j]<0]
        choices.append((len(positive)*len(negative),j,positive,negative))
    _,j,positive,negative = min(choices,key=lambda c:c[:2])
    result = [row[:j]+row[j+1:] for row in rows if row[j]==0]
    for p in positive:
        for n in negative:
            result.append(tuple(-n[j]*p[k]+p[j]*n[k]
                                for k in range(dim+1) if k!=j))
    reduced = normalize_inequalities(result)
    return reduced is not None and feasible_inequalities(reduced)


@lru_cache(maxsize=None)
def feasible_basis(basis):
    pivots = [next(i for i,x in enumerate(row) if x) for row in basis]
    free = [j for j in range(len(FORMS[0])) if j not in pivots]
    inequalities = [tuple(int(i==j) for i in range(len(free)))+(1,)
                    for j in range(len(free))]
    for p,row in zip(pivots,basis):
        inequalities.append(tuple(-row[j] for j in free)+(row[p],))
    reduced = normalize_inequalities(inequalities)
    return reduced is not None and feasible_inequalities(reduced)


def groups_for(basis):
    groups = {}
    for k,form in enumerate(FORMS):
        form = list(form)
        for row in basis:
            p = next(i for i,x in enumerate(row) if x)
            value = form[p]
            form = [row[p]*x-value*y for x,y in zip(form,row)]
        groups.setdefault(tuple(form),[]).append(k)
    return list(groups.values())


def candidates(basis,groups,negative):
    positive = []
    uncovered = []
    forced_count = 0
    for group in groups:
        signs = [((negative>>i)&1)==((negative>>j)&1) for i,j in (PAIRS[k] for k in group)]
        if any(signs):
            positive.append(group)
            forced_count += all(signs)
        else:
            uncovered.append(group)
    if uncovered:
        # Every pure-negative group must collide with a group that has a
        # positive contribution. Choose one, without losing any solution.
        target = min(uncovered,key=len)
        options = [(target,group) for group in positive]
    else:
        options = combinations(groups,2)
    output = set()
    for left,right in options:
        row = tuple(a-b for a,b in zip(FORMS[left[0]],FORMS[right[0]]))
        # A nonzero same-sign form cannot vanish at strictly positive gaps.
        if min(row)>=0 or max(row)<=0:
            continue
        child = add_equation(basis,row)
        if child!=basis and len(child)<=5 and feasible_basis(child):
            output.add(child)
    return output, not uncovered and forced_count<=9


def run(negative,limit):
    pending = [()]
    seen = set()
    modes = {}
    while pending:
        basis = pending.pop()
        if basis in seen:
            continue
        seen.add(basis)
        groups = groups_for(basis)
        children,possible = candidates(basis,groups,negative)
        if possible:
            key = tuple(sorted(sum(1<<k for k in g) for g in groups))
            modes.setdefault(key,basis)
        pending.extend(children-seen)
        if len(seen)%1000==0:
            print(f"mask={negative}, nodes={len(seen)}, pending={len(pending)}, modes={len(modes)}",flush=True)
        if limit and len(seen)>=limit:
            break
    return seen,pending,modes


def primitive_support(basis):
    if len(basis)!=5:
        return None
    pivots=[next(i for i,x in enumerate(row) if x) for row in basis]
    free=next(i for i in range(6) if i not in pivots)
    denominator=lcm(*(row[p] for p,row in zip(pivots,basis)))
    gaps=[0]*6
    gaps[free]=denominator
    for p,row in zip(pivots,basis):
        gaps[p]=-row[free]*denominator//row[p]
    assert min(gaps)>0
    divisor=0
    for value in gaps:
        divisor=gcd(divisor,value)
    support=[0]
    for value in gaps:
        support.append(support[-1]+value//divisor)
    return support


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mask",type=int,default=4)
    parser.add_argument("--limit",type=int,default=10000)
    args = parser.parse_args()
    seen,pending,modes = run(args.mask,args.limit)
    output = {"negative":args.mask,"nodes":len(seen),"pending":len(pending),
              "states":sorted(seen),
              "complete":not pending,"modes":[{"groups":key,"basis":basis,
                                               "support":primitive_support(basis)}
                                            for key,basis in modes.items()]}
    path = Path(__file__).with_name(f"seven-mask-{args.mask}.json")
    path.write_text(json.dumps(output,indent=1)+"\n",encoding="utf8")
    print(f"finished mask={args.mask}, nodes={len(seen)}, pending={len(pending)}, modes={len(modes)}",flush=True)
