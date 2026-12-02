"""Cross-check the exceptional roots with the split one column farther right.

Uses the Python standard library. For d-digit
roots put the cut at d-1 digits and construct low square residues by solving
a linear congruence modulo 5. The companion program cuts at d digits.
"""

import argparse
import itertools
from concurrent.futures import ProcessPoolExecutor

from math import isqrt


def weight_test(value, needed):
    # Leading or trailing digits already exceeding the budget give a quick exit.
    while value:
        value, group = divmod(value, 10000)
        needed -= SUM4[int(group)]
        if needed < 0:
            return False
    return needed == 0


SUM4 = tuple(sum(map(int, str(i))) for i in range(10000))


def regular(n):
    nonzero = [int(ch) for ch in str(n) if ch != "0"]
    return sum(nonzero) == 3 or sorted(nonzero) == [1, 5] or n == 6


def check_high(d):
    # root in [B,10B), so H in [B,100B). Each square interval contains at most one root.
    B = 10**(d-1)
    ten = [10**i for i in range(d+1)]
    count, exceptions = 0, []
    for highest in (d-1,d):
        first = ten[highest]
        for mass in range(1,5):
            for positions in itertools.combinations_with_replacement(ten[:highest+1], mass-1):
                prefix = first + sum(positions)
                start = prefix * B
                n = isqrt(start + B - 1)
                if n % 3 or n % 10 == 0:
                    continue
                tail = n*n - start
                if tail >= 0 and weight_test(tail, 9-mass):
                    count += 1
                    if not regular(n):
                        exceptions.append(int(n))
    return count, exceptions


def extend(state):
    k, B, u, remaining = state
    # Test each allowed digit in the square; invert the congruence for the root digit.
    digit = int((u*u//B) % 10)
    inverse = pow(int(u % 5), -1, 5)
    for next_digit in range(digit % 2, remaining+1, 2):
        z = (next_digit-digit)//2 * inverse % 5
        for next_root_digit in (z, z+5):
            yield (k+1, B*10, u+B*next_root_digit, remaining-next_digit)


def check_leading_digits(state):
    k, B, u, remaining = state
    count, exceptions = 0, []
    square_prefix = u*u//B
    # B=10^k is 1 modulo 3. Add one most significant digit, never zero.
    for z in range(1 + (-int(u % 3)-1) % 3, 10, 3):
        high = square_prefix + 2*u*z + B*z*z
        if weight_test(high, 5+remaining):
            count += 1
            n = u+B*z
            if not regular(n):
                exceptions.append(int(n))
    return count, exceptions


def traverse(job):
    state, cutoff = job
    pending = [state]
    total, exceptions = 0, []
    while pending:
        s = pending.pop()
        count, found = check_leading_digits(s)
        total += count
        exceptions.extend(found)
        if s[0] < cutoff-1:
            pending.extend(extend(s))
    return total, exceptions


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("digits", type=int)
    parser.add_argument("--workers", default=4, type=int)
    args = parser.parse_args()
    if args.digits < 2 or args.workers < 1:
        parser.error("use at least two digits and one worker")
    # For d=1 all squares have tail zero with this cut; check the roots directly.
    total = sum(sum(map(int,str(x*x))) == 9 for x in range(1,10))
    exceptions = [x for x in range(1,10) if sum(map(int,str(x*x))) == 9 and not regular(x)]
    frontier = [(1,10,u,4-u*u%10)
                for u in (1,2,8,9)]
    for _ in range(1, min(args.digits-1,5)):
        for s in frontier:
            n, found = check_leading_digits(s)
            total += n
            exceptions.extend(found)
        frontier = [v for s in frontier for v in extend(s)]
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        jobs = [pool.submit(traverse,(s,args.digits)) for s in frontier]
        for n, found in pool.map(check_high, range(args.digits,1,-1)):
            total += n
            exceptions.extend(found)
        for job in jobs:
            n, found = job.result()
            total += n
            exceptions.extend(found)
    expected_regular = args.digits*(args.digits+1)//2 + 2*args.digits - 1
    if len(set(exceptions)) != len(exceptions) or total != expected_regular+len(exceptions):
        raise RuntimeError("Inconsistent exception or regular root count")
    print(f"digits={args.digits} total={total} regular={expected_regular}")
    print("exceptions:", sorted(exceptions))
