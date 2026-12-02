"""Construct the factorial-lcm partition for the endpoint or a specified total."""
import argparse
import json
import math


def primes_up_to(k):
    sieve = bytearray([1]) * (k + 1)
    sieve[:2] = bytes(2)
    for p in range(2, math.isqrt(k) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((k - p*p) // p + 1)
    return {p for p in range(2, k + 1) if sieve[p]}


def prime_power_in_factorial(k, p):
    exponent = 0
    while k:
        k //= p
        exponent += k
    return p ** exponent


def partition(k, total=None):
    if k < 65:
        raise ValueError("This construction covers k >= 65.")
    if total is None:
        total = (1 << k) - 2
    if not (1 << k) - 2 <= total < 1 << (k + 1):
        raise ValueError("The proved range is 2^k - 2 <= total < 2^(k+1).")
    primes = primes_up_to(k)
    cover = [prime_power_in_factorial(k, 2)]
    cover.extend(prime_power_in_factorial(k, p) if p in primes else 1
                 for p in range(1, 2 * (k // 2) + 2, 2))
    remainder = total - sum(cover)
    coins = []
    exponent = 0
    while remainder:
        remainder, digit = divmod(remainder, 12)
        if digit:
            coins.append((digit, exponent))
        exponent += 1
    while len(cover) + len(coins) < k:
        i = next(i for i, (m, e) in enumerate(coins) if m > 1 or e > 0)
        m, e = coins.pop(i)
        coins.extend(((1, e), (m - 1, e)) if m > 1 else ((6, e - 1), (6, e - 1)))
    parts = cover + [m * 12**e for m, e in coins]
    if (len(parts) != k or min(parts) < 1 or sum(parts) != total
            or math.lcm(*parts) != math.factorial(k)):
        raise ArithmeticError(f"Invalid partition for k={k}")
    return parts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int)
    parser.add_argument("--total", type=int, help="defaults to 2^k - 2")
    args = parser.parse_args()
    print(json.dumps(partition(args.k, args.total)))
