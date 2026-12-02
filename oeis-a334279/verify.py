"""Exact checks for the three coefficients of OEIS A334279."""

import argparse
from itertools import permutations, product
from math import comb, factorial
from pathlib import Path
from urllib.request import Request, urlopen


TABLE_URL = "https://oeis.org/A334279/b334279.txt"


def translate(coefficients, offset):
    """Coefficients of P(q + offset), in increasing powers of q."""
    result = [0] * len(coefficients)
    for degree, value in enumerate(coefficients):
        for k in range(degree + 1):
            result[k] += value * comb(degree, k) * offset ** (degree - k)
    return result


def add_opposite_pair(previous):
    """The new pair uses one color in q ways, or two in q(q-1) ways."""
    one_color = translate(previous, -1)
    two_colors = translate(previous, -2)
    result = [0] * (len(previous) + 2)
    for k in range(len(previous)):
        result[k + 1] += one_color[k] - two_colors[k]
        result[k + 2] += two_colors[k]
    return result


def literal_quadruples(size):
    return sum(
        2 * abs(w - x) > size + abs(y - z)
        for w, x, y, z in product(range(size), repeat=4)
    )


def literal_permutations(size):
    # Even Python indices correspond to odd positions in the OEIS definition.
    return sum(
        all(p[i] != i for i in range(0, size, 2))
        for p in permutations(range(size))
    )


def read_table(content):
    table = {}
    for line in content.splitlines():
        data = line.partition("#")[0].strip()
        if data:
            index, value = map(int, data.split())
            if index in table:
                raise ValueError(f"duplicate table index {index}")
            table[index] = value
    return table


def check(actual, expected, label):
    if actual != expected:
        raise ValueError(f"{label}: got {actual}, expected {expected}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--oeis", action="store_true", help="fetch the OEIS b-file")
    source.add_argument("--bfile", type=Path, help="read a local copy of the b-file")
    args = parser.parse_args()
    table = None
    if args.oeis:
        request = Request(TABLE_URL, headers={"User-Agent": "A334279-reproduction/1.0 (https://github.com/balacccpbule-ux/left-to-solve-research)"})
        with urlopen(request, timeout=30) as response:
            table = read_table(response.read().decode("utf-8"))
    elif args.bfile:
        table = read_table(args.bfile.read_text(encoding="utf-8"))

    row = [1]
    index = 1
    for n in range(1, 51):
        row = add_opposite_pair(row)
        m = 2 * n - 1
        derangements_of_odd_positions = sum(
            (-1) ** j * comb(n, j) * factorial(m - j) for j in range(n + 1)
        )
        quadruples = 6 * comb(n, 2) + 40 * comb(n, 3) + 48 * comb(n, 4)
        check(-row[1], derangements_of_odd_positions, f"linear coefficient, n={n}")
        check(row[2 * n - 2], quadruples, f"third-highest coefficient, n={n}")
        check(row[2 * n - 1], -2 * n * (n - 1), f"second-highest coefficient, n={n}")
        if n <= 10:
            check(quadruples, literal_quadruples(m), f"literal quadruples, n={n}")
        if n <= 5:
            check(-row[1], literal_permutations(m), f"literal permutations, n={n}")
        if table is not None:
            for k, value in enumerate(row):
                check(value, table[index + k], f"OEIS index {index+k}, n={n}, k={k}")
        index += len(row)

    print("Three coefficients checked for n=1..50.")
    print("Direct enumeration: quadruples for n=1..10, permutations for n=1..5.")
    if table is not None:
        print(f"Matched all {index-1} published coefficients of rows 1..50.")


if __name__ == "__main__":
    main()
