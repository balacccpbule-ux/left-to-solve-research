"""Finite verification of the decimal digit <= 4 classification."""

from itertools import product
from math import comb


def weight(n):
    return sum(map(int,str(n)))


if __name__ == "__main__":
    checked=solutions=0
    exceptions=set()
    for size in range(1,10):
        for rest in product(range(5),repeat=size-1):
            for first in range(1,5):
                n=int(str(first)+"".join(map(str,rest)))
                checked+=1
                if weight(n*n)==9:
                    solutions+=1
                    while n%10==0:
                        n//=10
                    assert weight(n)==3 or n==321
                    if weight(n)!=3:
                        exceptions.add(n)
    assert exceptions=={321}
    assert solutions==comb(11,3)+7
    print(f"roots checked = {checked}")
    print(f"weight-nine squares = {solutions}")
    print(f"normalized exceptions = {sorted(exceptions)}")
