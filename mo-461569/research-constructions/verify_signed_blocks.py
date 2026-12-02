"""Finite checks for the signed decimal block theorem, using only Python stdlib."""

import argparse
from math import isqrt
from random import Random


def weight(value):
    return sum(map(int, str(value)))


def evaluate(coefficients, base):
    value = 0
    for coefficient in reversed(coefficients):
        value = value * base + coefficient
    return value


def square(coefficients):
    result = [0] * (2 * len(coefficients) - 1)
    for i, a in enumerate(coefficients):
        for j, b in enumerate(coefficients):
            result[i + j] += a * b
    return result


def block_formula(coefficients, digits):
    """Return predicted decimal digit sum and number of borrowed blocks."""
    carry = 0
    constant = 0
    negatives = 0
    for coefficient in coefficients:
        adjusted = coefficient + carry
        if adjusted < 0:
            negatives += 1
            constant -= weight(-adjusted - 1)
            carry = -1
        else:
            constant += weight(adjusted)
            carry = 0
    if carry:
        raise ValueError("The polynomial must have positive leading coefficient")
    return 9 * negatives * digits + constant, negatives


def energy_vectors(length, budget):
    """Canonical vectors with positive constant term and nonzero leading term."""
    coefficients = []

    def visit(remaining):
        position = len(coefficients)
        if position == length:
            if coefficients[-1]:
                yield tuple(coefficients)
            return
        bound = isqrt(remaining)
        choices = range(1, bound+1) if position == 0 else range(-bound, bound+1)
        for coefficient in choices:
            cost = coefficient * coefficient
            if cost <= remaining:
                coefficients.append(coefficient)
                yield from visit(remaining - cost)
                coefficients.pop()

    yield from visit(budget)


def check_small_templates(max_energy, max_degree):
    checked = 0
    solutions = 0
    maximum_weight = max(weight(i) for i in range(max_energy+1))
    for length in range(1, max_degree+2):
        for coefficients in energy_vectors(length, max_energy):
            q = square(coefficients)
            for digits in (2, 3):
                root = evaluate(coefficients, 10 ** digits)
                actual = weight(root * root)
                predicted, negatives = block_formula(q, digits)
                assert predicted == actual, (coefficients, digits, predicted, actual)
                if actual == 9:
                    solutions += 1
                    assert all(c >= 0 for c in coefficients)
                    nonzero = sorted(c for c in coefficients if c)
                    assert sum(coefficients) == 3 or nonzero in ([1,5],[6])
                if negatives:
                    assert actual >= weight(q[0]) + negatives * (9*digits-maximum_weight)
            checked += 1
    return checked, solutions


def check_generic_formula():
    rng = Random(461569)
    for _ in range(5000):
        coefficients = [rng.randrange(-1000, 1001) for _ in range(rng.randrange(1, 15))]
        coefficients[-1] = rng.randrange(1, 1001)
        results = []
        for digits in (5, 6, 7):
            expected, negatives = block_formula(coefficients, digits)
            actual = weight(evaluate(coefficients, 10 ** digits))
            assert expected == actual
            results.append((actual, negatives))
        assert results[1][0] - results[0][0] == 9 * results[0][1]
        assert results[2][0] - results[1][0] == 9 * results[1][1]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--energy", type=int, default=38)
    parser.add_argument("--degree", type=int, default=6)
    args = parser.parse_args()
    if not 1 <= args.energy <= 38 or args.degree < 0:
        parser.error("use energy 1..38 and a nonnegative degree")
    templates, solutions = check_small_templates(args.energy, args.degree)
    check_generic_formula()
    print(f"energy <= {args.energy} templates checked = {templates}")
    print(f"digit-sum-nine evaluations, all standard = {solutions}")
    print("generic signed block formulas checked = 5000 x 3")
