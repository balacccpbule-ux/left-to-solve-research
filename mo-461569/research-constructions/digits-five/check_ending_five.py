"""Exact bounds and finite verification for ending_five.txt."""

from fractions import Fraction as F
from itertools import product
from math import isqrt


if __name__ == "__main__":
    lower=(F(14142135)+F(5,9))/10**7
    upper=F(14142136,10**7)
    assert lower*lower<2<2+F(25,10**10)<upper*upper
    lower=(F(31)+F(5,9))/10
    assert lower*lower<10<F(101025,10000)<F(32,10)**2
    assert F(3316,1000)**2<11<11+F(25,10**6)<F(3317,1000)**2
    assert F(447,100)**2<20<20+F(25,10**4)<F(448,100)**2
    assert F(39,8)>F(41,9)
    for value in (20025,2000025,200000025,1125,1100025):
        assert isqrt(value)**2!=value
    checked=1
    roots=[]
    for length in range(2,10):
        for middle in product(range(6),repeat=length-2):
            for first in range(1,6):
                n=int(str(first)+"".join(map(str,middle))+"5")
                checked+=1
                if sum(map(int,str(n*n)))==9:
                    roots.append(n)
                    assert n==45 or n-5 in {10**e for e in range(1,9)}
    assert sorted(roots)==sorted([45]+[10**e+5 for e in range(1,9)])
    print("all rational bounds and five exceptional small values verified")
    print(f"roots checked = {checked}")
    print(f"solutions = {sorted(roots)}")
