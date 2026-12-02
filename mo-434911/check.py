"""Exact checks for MathOverflow 434911. Run with Python 3.9 or later."""

from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import comb, factorial


@lru_cache(None)
def sequence(k):
    if k == 0:
        return 1
    v, bit = divmod(k, 2)
    if bit:
        return sequence(v)
    lowbit = v & -v
    return sequence(v) + sequence(v - lowbit) + sequence(k - lowbit)


@lru_cache(None)
def stirling(n, i):
    if n == 0:
        return int(i == 0)
    if i <= 0 or i > n:
        return 0
    return i * stirling(n - 1, i) + stirling(n - 1, i - 1)


def printed(n, p, i):
    result = (i - p + 1) * stirling(n, i) - stirling(n - p, i - p)
    for j in range(p - 1):
        difference = sum((-1)**k * comb(j, k) * (i - k)**p for k in range(j + 1))
        quotient, remainder = divmod(difference, factorial(j))
        assert remainder == 0
        result += (p - j - 1) * stirling(n - p, i - j) * quotient
    return result


def compact(n, p, i):
    return i * stirling(n, i) - sum(
        comb(p, h) * stirling(n - h, i - 1) for h in range(1, p + 1)
    )


def evaluate(coefficients, n, m):
    return sum((-1)**(n - i) * factorial(i) * i**m * c
               for i, c in enumerate(coefficients, start=1))


def check_grid():
    triples = coefficients = 0
    for n in range(3, 23):
        for p in range(1, n - 1):
            cs = [compact(n, p, i) for i in range(1, n + 1)]
            assert cs == [printed(n, p, i) for i in range(1, n + 1)], (n, p)
            coefficients += n
            for m in range(9):
                k = ((1 << n) - (1 << p) - 1) << m
                assert evaluate(cs, n, m) == sequence(k), (n, p, m)
                triples += 1
    print(f"{triples} original-recurrence comparisons; {coefficients} exact coefficient comparisons")


def check_permutations():
    # Read the excedance bits from most to least significant, omitting the
    # last position, which can never be an excedance.
    checked = visited = 0
    for size in range(4, 10):
        counts = Counter()
        for perm in permutations(range(size)):
            mask = 0
            for position, value in enumerate(perm[:-1]):
                mask = (mask << 1) | (value > position)
            counts[mask] += 1
            visited += 1
        for n in range(3, size):
            m = size - 1 - n
            for p in range(1, n - 1):
                k = ((1 << n) - (1 << p) - 1) << m
                cs = [compact(n, p, i) for i in range(1, n + 1)]
                assert counts[k] == evaluate(cs, n, m), (n, p, m)
                checked += 1
    print(f"{visited} actual permutations; {checked} parameter triples compared")


def partitions(word, blocks=0):
    if not word:
        yield ()
        return
    for choice in range(blocks + 1):
        for rest in partitions(word - 1, max(blocks, choice + 1)):
            yield (choice,) + rest


def check_blocks():
    checked = 0
    for n in range(3, 9):
        counts = Counter()
        for labels in partitions(n):
            i = len(set(labels))
            for p in range(1, n - 1):
                counts[p, i] += len(set(labels[:n-p]))
        for p in range(1, n - 1):
            for i in range(1, n + 1):
                assert compact(n, p, i) == counts[p, i], (n, p, i)
                checked += 1
    print(f"{checked} marked-block coefficients checked by enumerating set partitions")


if __name__ == "__main__":
    check_grid()
    check_permutations()
    check_blocks()
    assert [compact(4, 2, i) for i in range(1, 5)] == [1, 11, 11, 2]
    assert sequence(44) == 261
    print("n=4, p=2, m=2: a(44)=261")
