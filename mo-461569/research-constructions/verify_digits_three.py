"""Finite checks for digits_at_most_three.txt."""

from itertools import product


def weight(n):
    return sum(map(int,str(n)))


if __name__ == "__main__":
    checked=0
    solutions=0
    exceptional=set()
    # Include all positive roots with up to ten decimal digits, including trailing zeros.
    for digits in range(1,11):
        for rest in product((0,1,2,3),repeat=digits-1):
            for first in (1,2,3):
                n=int(str(first)+"".join(map(str,rest)))
                checked+=1
                if weight(n*n)==9:
                    solutions+=1
                    while n%10==0:
                        n//=10
                    assert weight(n)==3 or n==321
                    if weight(n)!=3:
                        exceptional.add(n)
    assert exceptional=={321}
    print(f"roots checked = {checked}")
    print(f"weight-nine squares = {solutions}")
    print(f"normalized exceptions = {sorted(exceptional)}")
