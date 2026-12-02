"""Recompute A265233 asymptotic coefficients and cross-check the array count."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, factorial


def log_multiplier(order):
    # Coefficients of 2F1(1/3,2/3;1;u^2(3+u)/4).
    coeff = [F(0)] * (order + 1)
    hyper = F(1)
    for k in range(order // 2 + 1):
        for r in range(min(k, order - 2*k) + 1):
            coeff[2*k+r] += hyper * F(comb(k, r) * 3**(k-r), 4**k)
        hyper *= F((3*k+1)*(3*k+2), 9*(k+1)**2)
    return coeff


def corrections(order):
    result = [F(0)] * (order + 1)
    # inv represents the product of (1-r*t)^(-1) through r=j.
    inv = [F(1)] + [F(0)] * order
    for j, d in enumerate(log_multiplier(order)):
        for k in range(1, order-j+1):
            inv[k] += j * inv[k-1]
        scale = (-1)**j * factorial(j) * d
        for k in range(order-j+1):
            result[j+k] += scale * inv[k]
    return result


def recurrence_residual(series):
    # Substitute a_n proportional to 12^n/n * sum c_j n^(-j)
    # into Jin's recurrence, then divide by 12^n*n.  t=1/n.
    terms = ((0, (1,)), (1, (-19,19,-6)), (2, (96,-192,96)),
             (3, (-144,432,-288)))
    degree = len(series)
    residual = [F(0)] * (degree+1)
    for shift, polynomial in terms:
        for j, value in enumerate(series):
            for k in range(degree-j+1):
                term = value * F(comb(j+k, k) * shift**k, 12**shift)
                for i, p in enumerate(polynomial):
                    if j+k+i <= degree:
                        residual[j+k+i] += p * term
    return residual


def columns_check(last):
    # Count labelled arrays using actual triples, retaining only the first
    # two symbol surpluses. The third is fixed by their sum.
    steps = Counter((col.count(0)-1, col.count(1)-1)
                    for col in product(range(3), repeat=3)
                    if col[0] != col[1] and col[1] != col[2])
    assert sum(steps.values()) == 12 and steps[(0, 0)] == 6
    table = {(0, 0): 1}
    counts = [1]
    for n in range(1, last+1):
        new = Counter()
        for (x,y), value in table.items():
            for (dx,dy), weight in steps.items():
                new[x+dx, y+dy] += value * weight
        table = new
        count, remainder = divmod(table[0,0], 6)
        assert remainder == 0
        counts.append(count)
        franel_sum = sum(comb(n,k) * 4**(n-k) *
                         sum(comb(k,j)**3 for j in range(k+1))
                         for k in range(n+1))
        assert 6 * count == franel_sum
    for n in range(4, last+1):
        assert (n*n*counts[n] - (19*n*n-19*n+6)*counts[n-1]
                + 96*(n-1)**2*counts[n-2]
                - 144*(n-1)*(n-2)*counts[n-3]) == 0
    return counts


def canonical_direct(n):
    # Read the three rows in order and check the actual first appearances.
    if n == 0:
        return 1
    columns = [col for col in product(range(3), repeat=3)
               if col[0] != col[1] and col[1] != col[2]]
    total = 0
    for grid in product(columns, repeat=n):
        stream = tuple(v for row in zip(*grid) for v in row)
        if tuple(dict.fromkeys(stream)) == (0, 1, 2):
            total += all(stream.count(v) == n for v in range(3))
    return total


def check_column_variance():
    # Enumerate proper columns with one distinguished colour and aggregate
    # by (last-is-zero, count-of-zeros). Symmetry gives all covariances.
    for q in range(3, 15):
        states = {(True, 1): 1, (False, 0): q-1}
        for _ in range(q-1):
            after = Counter()
            for (zero, hits), weight in states.items():
                if not zero:
                    after[True, hits+1] += weight
                after[False, hits] += weight * (q-1 if zero else q-2)
            states = after
        columns = q * (q-1)**(q-1)
        assert sum(states.values()) == columns
        variance = F(sum((k-1)**2 * w for (_, k), w in states.items()), columns)
        rho = F(-1, q-1)
        eigenvalue = F(q-2, q) + F(2*(q-1), q**3) * (1-rho**q)
        assert variance == F(q-1, q)*eigenvalue


if __name__ == "__main__":
    check_column_variance()
    print("Exact column variances agree for q=3..14.")
    series = corrections(16)
    assert series[:6] == [1, 0, F(1,3), F(2,3), 2, F(70,9)]
    assert all(x == 0 for x in recurrence_residual(series))
    print("Relative corrections c[0:11] =", ", ".join(map(str, series[:11])))
    print("Exact recurrence residual vanishes through degree 17.")
    a = columns_check(36)
    assert [canonical_direct(n) for n in range(5)] == a[:5]
    print("Direct row-major enumeration for n=0..4:", a[:5])
    assert a[:7] == [1,1,7,56,495,4686,46456]
    print("Array walk, Franel sum and recurrence agree through n=36; a(36) =", a[-1])
