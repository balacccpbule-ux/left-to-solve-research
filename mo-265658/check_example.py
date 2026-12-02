"""Integer-power certificates for the comparisons in MO 265658."""
from fractions import Fraction


def verify():
    # Intervals enclosing n^(281/100), in hundredths, with certified endpoints.
    floors = {1: 100, 2: 701, 3: 2191, 4: 4918, 5: 9206}
    for n, lo in floors.items():
        scaled_power = n**281 * 100**100
        assert lo**100 <= scaled_power < (lo + 1)**100

    # Compare leaf gain 2*((R+1)^p-1) with internal gain 2^T*R^p.
    for r, t, leaf_wins in [(3, 2, True), (4, 2, False),
                            (1, 3, True), (2, 3, False), (1, 4, False)]:
        leaf_lo = 2 * (floors[r + 1] - 100)
        leaf_hi = leaf_lo + 2
        internal_lo = 2**t * floors[r]
        internal_hi = internal_lo + 2**t
        assert (leaf_lo > internal_hi if leaf_wins else leaf_hi < internal_lo)

    # For p = 281/100, raise positive quantities to the 100th power.
    assert 49**100 < 4**281 < Fraction(197, 4)**100
    assert Fraction(36, 7)**281 < 100**100
    assert Fraction(201, 2)**100 < Fraction(31, 6)**281

    # Hence (36/7)^p < 100 < 2(1+4^p) < 201/2 < (31/6)^p.
    # The normalized right side for an integer scale q is (5+1/q)^p.
    # It decreases strictly, so the source inequality holds exactly for q=1,...,6.
    print("All five leaf/internal endpoint comparisons passed. Two-block scales 1-6 satisfy the strict inequality; all scales >=7 reverse it.")


if __name__ == "__main__":
    verify()
