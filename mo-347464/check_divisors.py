"""Enumerate all even completions for bounded minimum a, leaving b,c,d unbounded."""

import argparse
from fractions import Fraction
from math import gcd, isqrt


def divisors_of_square(q):
    divisors = [1]
    prime = 2
    while prime * prime <= q:
        power = 0
        while q % prime == 0:
            power += 1
            q //= prime
        if power:
            divisors = [d * prime**i for d in divisors for i in range(2 * power + 1)]
        prime += 1 if prime == 2 else 2
    if q > 1:
        divisors = [d * q**i for d in divisors for i in range(3)]
    return divisors


def square_index(p, r):
    n, remainder = divmod(r, p)
    if remainder or n < 3:
        return None
    root = isqrt(n + 1)
    return root if root * root == n + 1 else None


def completions(a, c):
    A, C = a * a - 1, c * c - 1
    if not 0 < A < C:
        raise ValueError("require 2 <= a < c")
    g = gcd(C - A, A * C)
    p, q = (C - A) // g, A * C // g
    cutoff = q - p * C
    if cutoff < 1:
        return
    for u in divisors_of_square(q):
        if u > cutoff:
            continue
        d = square_index(p, q - u)
        b = square_index(p, q*q // u - q)
        if b is not None and d is not None:
            yield a, b, c, d


def self_check():
    # Both the equal-middle and distinct-middle branches occur over unrestricted integers.
    examples = [(3, 11, 4, 4), (5, 19, 6, 8), (15, 111, 21, 21), (67, 307, 71, 169)]
    for a, b, c, d in examples:
        assert (a, b, c, d) in set(completions(a, c))
    terms = {n: Fraction(1, n*n - 1) for n in range(2, 33)}
    for a in range(2, 32):
        for c in range(a + 1, 33):
            expected = {(a, b, c, d) for d in range(c, 33) for b in range(d+1, 33)
                        if terms[a] + terms[b] == terms[c] + terms[d]}
            actual = {row for row in completions(a, c) if row[1] <= 32}
            assert actual == expected, (a, c, actual, expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("max_minimum", type=int, nargs="?", default=100)
    args = parser.parse_args()
    if args.max_minimum < 2:
        parser.error("max_minimum must be at least 2")
    self_check()
    count = pairs = 0
    for a in range(2, args.max_minimum + 1, 2):
        # Q-P*C>0 requires C<2*A, hence c*c <= 2*a*a-2.
        for c in range(a + 2, isqrt(2*a*a - 2) + 1, 2):
            pairs += 1
            for row in completions(a, c):
                if all(n % 2 == 0 for n in row):
                    count += 1
                    print(*row)
    print(f"minimum <= {args.max_minimum}; even pairs (a,c): {pairs}; nontrivial solutions: {count}")


if __name__ == "__main__":
    main()
