"""Exact small tables for the six-run zero-second-run prefix argument."""
from fractions import Fraction
from math import ceil
from random import Random


def weight(n):
    return sum(map(int,str(n)))


def square_prefix_interval(prefix):
    length=len(str(prefix))
    divisor=10**(len(str(prefix*prefix))-length)
    return range(prefix*prefix//divisor,((prefix+1)**2-1)//divisor+1)


def prefix_weight(prefix):
    return min(weight(x) for x in square_prefix_interval(prefix))


if __name__=='__main__':
    blocks=[(a*int('1'*p),p) for a in range(1,10) for p in range(1,11)
            if weight((a*int('1'*p))**2)<=8]
    assert blocks==[(1,1),(11,2),(2,1),(4,1),(5,1)]
    positive_prefixes=[int(str(a)*p+str(b)*(11-p)) for a in range(1,10)
                       for b in range(1,10) if a!=b for p in range(1,11)]
    assert len(positive_prefixes)==720
    assert min(prefix_weight(P) for P in positive_prefixes)==10
    for nu in range(1,81):
        assert pow(10,9,81)==1
        period=nu*((10**9-1)//81)
        assert weight(period)>=9
        for length in range(9):
            assert weight(nu*10**length//81)>=length-1
    table=[]
    for A,p in blocks:
        j=len(str(A*A))-p
        base_weight=weight(A*A)+weight(2*A)
        for z in (0,1):
            for c in range(9):
                h=10-c
                low=ceil(10**z-Fraction(2*A*h,10**j))-1
                high=ceil(10**z-Fraction(2*A*(h-1),10**j))-1
                survivors=[k for k in range(max(0,low),high+1)
                           if base_weight+weight(k)<=8]
                if survivors:
                    table.append((A,z,c,base_weight+min(map(weight,survivors))))
    expected=[(1,1,5,3),(1,1,6,4),(1,1,7,6),(1,1,8,8),
              (11,1,5,8),(2,1,7,8),(5,1,0,8),(5,1,1,8)]
    assert table==expected,table
    for length,bound in ((2,1),(6,5),(9,8)):
        R=(10**length-1)//9
        assert min(weight((-2*(d*R+1))%10**length) for d in range(9))==bound
    rng=Random(461569)
    accepted={(A,c) for A,z,c,w in expected}
    for _ in range(4000):
        A,p=rng.choice(blocks)
        q=rng.randrange(p+1,101)
        r=rng.randrange(21,81)
        b=rng.randrange(1,10)
        c=rng.choice([d for d in range(10) if d!=b])
        P=(A*10**(q+r)+b*(10**r-1)//9)*10+c
        w=prefix_weight(P)
        if b!=9:
            assert w>=12,(A,q,r,b,c,w)
        if w<=8:
            j=len(str(A*A))-p
            assert b==9 and q==r-j and (A,c) in accepted,(A,q,r,b,c,w)
    for r in range(21,81):
        P=10**(2*r+2)+10**(r+2)-45
        offsets=list(square_prefix_interval(P))
        base=10**(2*r+2)+2*10**(r+2)
        assert offsets==[base+9,base+10,base+11]
    print('allowed leading blocks',blocks)
    print('720 positive second-run prefixes have minimum square prefix weight 10')
    print('80 denominator-81 period tables and all prefixes checked')
    print('offset table (A,z,c,minimum weight)',table)
    print('4000 long-prefix exact intervals agree with the universal exclusions')
