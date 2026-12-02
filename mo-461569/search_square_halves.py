"""Exhaust all n < 10**digits with n % 10 != 0 and decimal weight(n*n) = 9."""

import argparse
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations_with_replacement
from math import isqrt


WEIGHT = [sum(map(int, str(i))) for i in range(10000)]
LIFTS = {
    (q, r, budget): [
        (z, (q + 2 * r * z) % 10) for z in range(10)
        if (q + 2 * r * z) % 10 <= budget
    ]
    for q in range(10) for r in range(5) for budget in range(5)
}


def has_weight(x, wanted):
    while x and wanted >= 0:
        x, chunk = divmod(x, 10000)
        wanted -= WEIGHT[chunk]
    return x == 0 and wanted == 0


def high_half(d):
    base = 10**d
    powers = [10**i for i in range(d)]
    hits = []
    if d == 1:
        return [n for n in range(1, 10) if n*n // 10 <= 4 and has_weight(n*n, 9)]
    for top in (d - 2, d - 1):
        for extra in range(4):
            # Remove one unit at the leading position from the high half.
            for places in combinations_with_replacement(powers[:top+1], extra):
                high = powers[top] + sum(places)
                start = high * base
                end = start + base
                root = isqrt(start - 1) + 1
                root += -root % 3
                while root*root < end:
                    if root % 10 and has_weight(root*root - start, 8 - extra):
                        hits.append(root)
                    root += 3
    return hits


def children(state):
    d, base, root, high, low_weight = state
    for z, added in LIFTS[high % 10, root % 5, 4 - low_weight]:
        # (root + z*base)^2 = low + base*(high + 2*root*z + z²*base).
        yield (d+1, base*10, root+z*base,
               (high + z*(2*root + z*base))//10, low_weight+added)


def low_hits(state):
    _, base, root, high, low_weight = state
    return root >= base//10 and root % 3 == 0 and has_weight(high, 9-low_weight)


def low_subtree(job):
    initial, max_digits = job
    pending = [initial]
    hits = []
    while pending:
        state = pending.pop()
        if low_hits(state):
            hits.append(state[2])
        if state[0] < max_digits:
            pending.extend(children(state))
    return hits


def search(max_digits, workers):
    frontier = [(1, 10, n, n*n//10, n*n%10)
                for n in range(1, 10) if n*n%10 <= 4]
    low = []
    for _ in range(1, min(5, max_digits)):
        low.extend(s[2] for s in frontier if low_hits(s))
        frontier = [child for s in frontier for child in children(s)]
    with ProcessPoolExecutor(max_workers=workers) as pool:
        low_jobs = [pool.submit(low_subtree, (s, max_digits)) for s in frontier]
        highs = pool.map(high_half, range(max_digits, 0, -1))
        high = [n for result in highs for n in result]
        low.extend(n for job in low_jobs for n in job.result())
    hits = high + low
    if len(set(hits)) != len(hits) or any(n%10 == 0 or not has_weight(n*n,9) for n in hits):
        raise RuntimeError("Duplicate or invalid root")
    return sorted(hits), len(high), len(low)


def regular(max_digits):
    powers = [10**e for e in range(max_digits)]
    return ({x+y+1 for x,y in combinations_with_replacement(powers,2)}
            | {5*x+1 for x in powers} | {x+5 for x in powers})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("digits", type=int)
    parser.add_argument("--workers", type=int, default=4)
    args = parser.parse_args()
    if args.digits < 1 or args.workers < 1:
        parser.error("digits and workers must be positive")
    roots, high_count, low_count = search(args.digits, args.workers)
    standard = regular(args.digits)
    if not standard.issubset(roots):
        raise RuntimeError("Missing regular roots")
    if args.digits <= 6:
        direct = [n for n in range(1,10**args.digits) if n%10 and has_weight(n*n,9)]
        if roots != direct:
            raise RuntimeError("Direct exhaustive check disagrees")
    print(f"digits={args.digits} high={high_count} low={low_count} regular={len(standard)}")
    print("exceptions:", sorted(set(roots)-standard))
