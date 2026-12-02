"""Independent exact checks for the infinite vanishing theorem in OEIS A290268."""

from collections import defaultdict
from functools import lru_cache
from math import comb, factorial


def derivative_rows(last):
    row = {(0, 0): 1}
    for n in range(last + 1):
        yield n, row
        next_row = defaultdict(int)
        for (power, log_power), coefficient in row.items():
            next_row[power + 1, log_power + 1] += 2 * coefficient
            next_row[power + 1, log_power] += coefficient
            next_row[power - 1, log_power] += power * coefficient
            if log_power:
                next_row[power - 1, log_power - 1] += log_power * coefficient
        row = {key: value for key, value in next_row.items() if value}


@lru_cache(maxsize=None)
def shifted_falling(n, z):
    """Coefficients in y of (z+y)(z+y-1)...(z+y-n+1)."""
    if not n:
        return (1,)
    previous = shifted_falling(n - 1, z)
    scalar = z - n + 1
    return tuple(a * scalar + b for a, b in zip((*previous, 0), (0, *previous)))


def difference(n, k, depth):
    return sum(
        (-1) ** (k - r) * comb(k, r) * shifted_falling(n, 2 * (depth + r))[depth]
        for r in range(k + 1)
    )


def check(last=48):
    coefficients = holes = 0
    sample = None
    for n, row in derivative_rows(last):
        conjectured = (n*n//2 + n + 1) if n % 2 == 0 else ((n+1)**2//2 - (n+1)//8)
        assert len(row) == conjectured, (n, len(row), conjectured)
        if n % 2:
            for k in range((n - 1)//2):
                assert row.get((-1, k), 0) > 0, (n, -1, k)
        for k in range(n + 1):
            for depth in range(n - k + 1):
                power = 2 * (k + depth) - n
                actual = row.get((power, k), 0)
                assert difference(n, k, depth) == factorial(k) * actual, (n, power, k)
                coefficients += 1
                if depth > 0 and n == 2*k + 4*depth + 1 and (k + depth) % 2 == 0:
                    assert actual == 0
                    holes += 1
        if n == 7:
            sample = [row.get((-3, k), 0) for k in range(3)]
    assert sample is None or sample == [28, 0, 0], sample
    print(f"n=0..{last}: {coefficients} coefficient comparisons and {holes} prescribed holes.")
    print("Seventh derivative, x^-3 column at log powers 0,1,2:", sample)


if __name__ == "__main__":
    check()

