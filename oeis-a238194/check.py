"""Direct modular search for all prime-square divisors p² with p < 85."""

from math import isqrt


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def is_hit(n, p):
    m = p * p
    first = pow(n, n, m)
    second = pow(n - 1, n - 1, m)
    return (first + (second if n % 2 == 0 else -second)) % m == 0


def main():
    listed = {
        130, 257, 487, 528, 815, 897, 1176, 1225, 1320, 1373, 1430,
        2029, 2050, 2084, 2198, 2247, 2526, 2608, 2895, 2936, 2958,
        3166, 3679, 3849, 3909, 3950, 4237, 4319, 4598, 4647, 4723,
        4795, 5472, 5487, 5620, 5669, 5948, 6030, 6317, 6358, 6588,
        6677, 6936, 7101,
    }
    covered = set()
    for p in filter(is_prime, range(2, 85)):
        period = p * (p - 1)
        residues = [r for r in range(2, 2 + period) if is_hit(r, p)]
        direct = {n for n in range(2, 7102) if is_hit(n, p)}
        periodic = {n for n in range(2, 7102) if 2 + (n-2) % period in residues}
        assert direct == periodic
        if residues:
            print(f"p={p}, period={period}, representatives={residues}, bounded hits={len(direct)}")
        covered.update(direct)
    assert covered == listed - {1430, 2029}
    assert is_hit(1430, 179) and is_hit(2029, 179)
    print(f"{len(covered)} listed indices covered by small primes; zero unlisted indices hit.")


if __name__ == "__main__":
    main()
