"""Verify the exponent bound for n² = 100(10^a + 10^b) + 16.

Run with Python 3.8+; only the standard library is needed.
The JSON file supplies proposed filters. This program checks each period and
enumerates every square residue, so it need not assume any modulus is prime.
"""

import json
from pathlib import Path


def verify(stages):
    modulus = 1
    # Ordered pairs throughout. Both (a, b) and (b, a) are retained.
    survivors = {(0, 0)}
    for stage in stages:
        lift = stage["lift"]
        if not isinstance(lift, int) or lift < 2:
            raise ValueError("Invalid lift")
        next_modulus = modulus * lift
        candidates = {
            (a + i * modulus, b + j * modulus)
            for a, b in survivors
            for i in range(lift)
            for j in range(lift)
        }
        for p in stage["moduli"]:
            if p < 2 or pow(10, next_modulus, p) != 1:
                raise ValueError(f"Invalid period {next_modulus} modulo {p}")
            squares = bytearray(p)
            for root in range(p):
                squares[root * root % p] = 1
            exponents = {a for a, _ in candidates} | {b for _, b in candidates}
            powers = {e: pow(10, e, p) for e in exponents}
            candidates = {
                (a, b) for a, b in candidates
                if squares[(100 * (powers[a] + powers[b]) + 16) % p]
            }
        survivors = candidates
        modulus = next_modulus
    return modulus, survivors


if __name__ == "__main__":
    path = Path(__file__).with_name("suffix16-certificate.json")
    stages = json.loads(path.read_text(encoding="utf-8"))
    modulus, pairs = verify(stages)
    lower = min(min(a, b) for a, b in pairs)
    upper_coordinate = min(max(a, b) for a, b in pairs)
    if lower != 43833800796204358098293150015999999:
        raise ValueError(f"Unexpected lower bound: {lower}")
    print(f"stages = {len(stages)}")
    print(f"modulus = {modulus}")
    print(f"ordered residue pairs = {len(pairs)}")
    print(f"min(a,b) >= {lower}")
    print(f"max(a,b) >= {upper_coordinate}")
