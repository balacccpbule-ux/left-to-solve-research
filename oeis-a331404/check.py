"""Reproduce exact and numerical checks for OEIS A331404.

The integer recurrence and finite inequalities use exact arithmetic. The
mpmath integrals and asymptotic evaluations provide numerical corroboration.
Run ``python check.py --oeis`` to also compare the live 201-term OEIS b-file,
or ``python check.py --oeis PATH`` to compare a saved copy.
"""

from __future__ import annotations

import argparse
import math
from pathlib import Path
from urllib.request import Request, urlopen

import mpmath as mp


MAX_N = 404
OEIS_URL = "https://oeis.org/A331404/b331404.txt"
REFERENCE_TERMS = (
    1, 1, -1, -7, 19, 229, -1009, -17263, 105211, 2332141,
    -18148681, -494079367, 4678377859, 151026527989,
    -1684778524129, -62909200846303, 807879476432971,
    34252260613710781, -497629527847938361, -23615390533271153527,
    382915997208515638099, 20108383384185058286149,
)


def sequence() -> list[int]:
    """Evaluate the defining integer recurrence through n = 404."""
    values = [1]
    for n in range(1, MAX_N + 1):
        value = sum(
            (-1) ** (n - k)
            * math.comb(n, k)
            * values[k - 1]
            * values[n - k]
            for k in range(1, n + 1)
        )
        values.append(value)
    return values


def exact_checks(values: list[int]) -> None:
    assert tuple(values[: len(REFERENCE_TERMS)]) == REFERENCE_TERMS
    for n, value in enumerate(values):
        assert ((-1) ** (n // 2)) * value > 0, ("sign", n, value)

    # M_p(m) = (-1)^m a(2m+p)/(2m+p)!, for p = 0, 1.
    # M_p(m+1)/M_p(m) < M_p(m+2)/M_p(m+1).
    # Clearing positive integer denominators gives the inequality below.
    for parity, label in ((0, "even"), (1, "odd")):
        comparisons = 0
        for n in range(parity, MAX_N - 3, 2):
            left = abs(values[n + 2]) ** 2 * (n + 3) * (n + 4)
            right = abs(values[n] * values[n + 4]) * (n + 1) * (n + 2)
            assert left < right, ("normalized moment ratio", n)
            comparisons += 1
        print(f"Exact {label} moment ratios strictly increase in {comparisons} comparisons.")
    print(f"Exact recurrence and signs checked for all n = 0..{MAX_N}.")
    print(f"Offline reference check matched {len(REFERENCE_TERMS)} published initial terms.")


def compare_oeis(values: list[int], source: str) -> None:
    if source == "live":
        request = Request(OEIS_URL, headers={"User-Agent": "A331404-reproducibility-check"})
        with urlopen(request, timeout=30) as response:
            content = response.read().decode("utf-8-sig")
    else:
        content = Path(source).read_text(encoding="utf-8-sig")

    published: dict[int, int] = {}
    for line in content.splitlines():
        text = line.partition("#")[0].strip()
        if text:
            index, value = text.split()
            n = int(index)
            assert n not in published, ("duplicate OEIS index", n)
            published[n] = int(value)
    assert all(n in published for n in range(201)), "OEIS comparison needs indices 0..200."
    for n in range(201):
        assert values[n] == published[n], ("OEIS mismatch", n, values[n], published[n])
    print("OEIS b-file check matched all 201 integers for n = 0..200.")


def moment_integrand(y: mp.mpf, m: int, parity: int, rho: mp.mpf) -> mp.mpf:
    if y == 0:
        if parity == 0:
            return rho ** (-2 * m - 1)
        return mp.sqrt(3) * rho ** (-2 * m - 2)
    sinh_y = mp.sinh(y)
    cosh_y = mp.cosh(y)
    radius = mp.sqrt(4 * sinh_y**2 - y**2)
    parameter = radius * cosh_y / sinh_y - mp.acos(y / (2 * sinh_y))
    if parity == 0:
        return parameter ** (-2 * m - 1)
    radius_derivative = (4 * sinh_y * cosh_y - y) / radius
    return radius_derivative * parameter ** (-2 * m - 2)


def numerical_checks(values: list[int]) -> None:
    mp.mp.dps = 80
    rho = mp.sqrt(3) - mp.pi / 3
    tolerance = mp.mpf("1e-45")
    print("Moment quadrature is numerical corroboration at 80-digit working precision.")
    for parity, label in ((0, "even"), (1, "odd")):
        for m in range(6):
            n = 2 * m + parity
            expected = mp.mpf(((-1) ** m) * values[n]) / math.factorial(n)
            integral = mp.quad(
                lambda y: moment_integrand(y, m, parity, rho),
                [0, 1, 4, mp.inf],
            ) / mp.pi
            if parity == 0 and m == 0:
                integral += mp.mpf(1) / 2
            relative_error = abs(integral / expected - 1)
            assert relative_error < tolerance, ("moment quadrature", label, m, relative_error)
            print(
                f"  {label} m={m}: {mp.nstr(integral, 32)}, "
                f"relative error {mp.nstr(relative_error, 4)}"
            )

    leading_constant = 1 / mp.sqrt(2 * mp.sqrt(3) * rho)
    sigma = (mp.mpf(1), mp.sqrt(3), mp.mpf(-1), -mp.sqrt(3))
    print("Two-term asymptotic evaluations provide finite numerical corroboration.")
    for n in (400, 401):
        multiplier = -7 if n % 2 == 0 else 17
        correction = -mp.mpf(1) / 8 + multiplier * rho / (36 * mp.sqrt(3))
        exact_coefficient = mp.mpf(values[n]) / math.factorial(n)
        leading = (
            leading_constant * sigma[n % 4] * rho ** (-n) / mp.sqrt(mp.pi * n)
        )
        scaled = exact_coefficient / leading
        residual = scaled - 1 - correction / n
        relative_error = abs(leading * (1 + correction / n) / exact_coefficient - 1)
        assert relative_error < mp.mpf("3e-7"), ("two-term asymptotic", n, relative_error)
        print(
            f"  n={n}: k={mp.nstr(correction, 28)}, "
            f"relative error {mp.nstr(relative_error, 12)}, "
            f"n^2 scaled residual {mp.nstr(n * n * residual, 16)}"
        )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--oeis", nargs="?", const="live", metavar="PATH",
        help="compare the live OEIS b-file, or the supplied local b-file",
    )
    options = parser.parse_args()
    values = sequence()
    exact_checks(values)
    if options.oeis is not None:
        compare_oeis(values, options.oeis)
    numerical_checks(values)
    print("All requested finite checks passed.")


if __name__ == "__main__":
    main()
