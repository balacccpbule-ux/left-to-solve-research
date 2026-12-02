"""Verify the finite part of the three-term square classification.

For 1 <= A,C <= 3, 1 <= B <= 9, h >= 1 and 0 <= n <= 2h,
    Y² = A²*10^(2h) + B*10^n + C²
has a solution exactly when n=h and B=2*A*C. The written argument
handles h>=30. This script checks every remaining parameter tuple.
"""

from math import isqrt


if __name__ == "__main__":
    checked = 0
    solutions = 0
    for h in range(1, 30):
        powers = [10**e for e in range(2*h+1)]
        for a in range(1, 4):
            for c in range(1, 4):
                for b in range(1, 10):
                    for n in range(2*h+1):
                        checked += 1
                        value = a*a*powers[2*h] + b*powers[n] + c*c
                        root = isqrt(value)
                        is_square = root*root == value
                        is_family = n == h and b == 2*a*c
                        if is_square != is_family:
                            raise ArithmeticError((a,b,c,h,n,root,value))
                        if is_square:
                            solutions += 1
                            assert root == a*10**h+c
    print(f"All {checked} parameter tuples verified.")
    print(f"All {solutions} solutions belong to the stated family.")
