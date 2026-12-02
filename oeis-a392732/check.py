"""Recompute the universal collision certificates and check selected bases directly."""

from argparse import ArgumentParser
from math import lcm


def factor(value):
    factors = []
    prime = 2
    while prime * prime <= value:
        exponent = 0
        while value % prime == 0:
            value //= prime
            exponent += 1
        if exponent:
            factors.append((prime, exponent))
        prime = 3 if prime == 2 else prime + 2
    if value > 1:
        factors.append((value, 1))
    return factors


def unit_exponent(factors):
    result = 1
    for p, e in factors:
        component = (p - 1) * p ** (e - 1)
        if p == 2 and e >= 3:
            component //= 2
        result = lcm(result, component)
    return result


def collision(exponent, start):
    two_part = exponent & -exponent
    small, large = sorted((2 * two_part, exponent // two_part))
    left = (large - small - 1) // 2
    if left < start:
        left += ((start - left + large - 1) // large) * large
    return left, left + small


def triangular(i):
    return i * (i + 1) // 2


def check_universal(n, s):
    for m in range(1, 4 * n):
        factors = factor(m)
        i, j = collision(unit_exponent(factors), s + 2)
        assert 0 <= i < j < n, (m, i, j)
        a, b = triangular(i), triangular(j)
        for p, e in factors:
            # Check at each prime power, independently of the lcm used above.
            assert a >= e
            period = (p - 1) * p ** (e - 1) if p != 2 else 2 ** max(e - 2, 0)
            if p == 2 and e == 2:
                period = 2
            assert (b - a) % period == 0, (m, p, e, a, b)
    return 4 * n - 1


def separates(c, n, m):
    # Direct recurrence with early exit. No factorization, order or lemma is used.
    seen = bytearray(m)
    value, multiplier = 1 % m, c % m
    for _ in range(n):
        if seen[value]:
            return False
        seen[value] = 1
        value = value * multiplier % m
        multiplier = multiplier * c % m
    return True


def run(s, bases):
    if s < 9:
        raise ValueError("the sufficient criterion in the paper assumes s >= 9")
    n = 2**s
    candidates = (n + 1, 2 * n + 1, 3 * n + 1, 4 * n - 5, 4 * n - 1)
    divisors = [factor(x)[0][0] for x in candidates]
    assert all(1 < p < x and x % p == 0 for x, p in zip(candidates, divisors))
    print(f"s={s}, n={n}, five proper divisors={divisors}", flush=True)
    print(f"Universal collision certificates verified: {check_universal(n, s)}", flush=True)
    for c in bases:
        if c % 8 not in (3, 5):
            raise ValueError(f"base {c} must be 3 or 5 modulo 8")
        # m < n is impossible by pigeonhole.
        first = next(m for m in range(n, 4 * n + 1) if separates(c, n, m))
        assert first == 4 * n
        print(f"Direct modular recurrence: D({c}, {n}) = {first}", flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--s", type=int, nargs="+", default=[9, 13])
    parser.add_argument("--bases", type=int, nargs="+", default=[3, -3, 5, -5, 45])
    args = parser.parse_args()
    for exponent in args.s:
        run(exponent, args.bases)
