"""Compare single-heap mex, the odd-heap criterion and direct normal play."""

from functools import lru_cache


@lru_cache(None)
def can_win(heaps):
    """Play the original move rules on a sorted tuple of nonempty heaps."""
    for index, size in enumerate(heaps):
        other = heaps[:index] + heaps[index + 1:]
        remainders = [(size - 1,)]
        if size >= 2:
            remainders += [(a, size - 2 - a) for a in range((size - 2) // 2 + 1)]
        for parts in remainders:
            next_position = tuple(sorted(other + tuple(p for p in parts if p)))
            if not can_win(next_position):
                return True
    return False


def values(limit):
    g = [0]
    for n in range(1, limit + 1):
        options = {g[n - 1]}
        options.update(g[a] ^ g[n - 2 - a] for a in range(n - 1))
        value = 0
        while value in options:
            value += 1
        g.append(value)
    return g


def main():
    limit = 2048
    g = values(limit)
    for n in range(25):
        if can_win((n,) if n else ()) != (g[n] != 0):
            raise ValueError(f"move-tree mismatch at heap {n}")
    for n in range(2, limit + 1, 2):
        if g[n] == 0:
            raise ValueError(f"unexpected even losing heap {n}")
    for n in range(3, limit + 1, 2):
        k = (n - 3) // 2
        has_pair = any(g[2*i] == g[2*(k-i)+1] for i in range(k + 1))
        if has_pair != (g[n] != 0):
            raise ValueError(f"odd-heap mismatch at {n}")
    expected = [0, 3, 11, 19, 29, 45, 71, 97, 123, 149, 175, 313, 407]
    actual = [n for n, value in enumerate(g) if value == 0]
    if actual != expected:
        raise ValueError(f"OEIS prefix mismatch: {actual}")
    print("Direct move tree agrees for n = 0..24.")
    print(f"Move criteria agree for n = 2..{limit}.")
    print(f"Losing sizes in 0..{limit}: {actual}")


if __name__ == "__main__":
    main()
