"""Exact checks for the A341920 all-n formal-series derivation.

The counting inputs are Tutte's published formulas. This program independently
recovers the simple-core counts by the separator substitution, then compares
the conjectured expression and OEIS data. Python's standard library suffices.
"""

import argparse
from fractions import Fraction as Q
from math import comb,factorial
from pathlib import Path
from urllib.request import urlopen


def choose(n,k):
    return comb(n,k) if 0<=k<=n else 0


def triangle(n):
    value=Q(2*factorial(4*n+1),factorial(n+1)*factorial(3*n+2))
    assert value.denominator==1
    return value.numerator


def pentagon(n):
    # Tutte (5.10), specialized to m=2, evaluated as the original finite sum.
    total=Q(0)
    for j in range(min(2,n-1)+1):
        numerator=factorial(4*n+7-j)*(j+4)*(2-3*j)
        denominator=(factorial(j)*factorial(j+1)*factorial(2-j)
                     *factorial(4-j)*factorial(n-j-1))
        total+=Q(numerator,denominator)
    total*=Q(72,factorial(3*n+9))
    assert total.denominator==1
    return total.numerator


def multiply(a,b,degree):
    out=[0]*(degree+1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b[:degree-i+1]):
                out[i+j]+=x*y
    return out


def cores(degree):
    g=[triangle(i) for i in range(degree+1)]
    g2=multiply(g,g,degree)
    power=multiply(g2,g,degree)
    powers=[]
    for n in range(1,degree+1):
        power=multiply(power,g2,degree)
        powers.append(power)
    result=[0]*(degree+1)
    for n in range(1,degree+1):
        result[n]=pentagon(n)-sum(result[k]*powers[k-1][n-k] for k in range(1,n))
    return result


def proposed(n):
    value=Q(5*(5*n-3)*choose(3*n,n),(n+1)*(2*n+1)*(2*n+3))
    assert value.denominator==1
    return value.numerator


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core-degree",type=int,default=50)
    parser.add_argument("--oeis",action="store_true",help="download and compare the public 500-term table")
    args=parser.parse_args()
    values=cores(args.core_degree)
    for n in range(1,args.core_degree+1):
        a=proposed(n)
        assert values[n]==a
        lagrange=Q(choose(3*n,n-1)+4*choose(3*n,n-2)-12*choose(3*n,n-3),n)
        assert lagrange==a
        b=Q(choose(4*n+5,n-1)+7*choose(4*n+5,n-2)
            -15*choose(4*n+5,n-3)-45*choose(4*n+5,n-4),n)
        assert b==pentagon(n)
        if n<args.core_degree:
            ratio=Q(3*(3*n+1)*(3*n+2)*(5*n+2),2*(n+2)*(2*n+5)*(5*n-3))
            assert a*ratio==values[n+1]
    print(f"Tutte separator substitution independently agrees through n={args.core_degree}.")
    print("First counts:",values[1:13])
    if args.oeis:
        cached=Path(__file__).with_name("oeis-b341920.txt")
        if cached.exists():
            data=cached.read_text(encoding="utf-8-sig")
        else:
            data=urlopen("https://oeis.org/A341920/b341920.txt",timeout=30).read().decode()
        count=0
        for line in data.splitlines():
            if line.strip() and not line.startswith("#"):
                n,value=map(int,line.split()[:2])
                assert proposed(n)==value,(n,value)
                count+=1
        print(f"All {count} public OEIS values agree with the expression.")
