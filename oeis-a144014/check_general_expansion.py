"""Exact rational consistency checks for the p,q Puiseux calculation.

This checks a finite parameter grid. The parameter formulas are established
by the algebra in general-pq-theorem.txt. Python's standard library suffices.
"""

from fractions import Fraction as Q
from math import comb


def multiply(a,b,limit):
    out={}
    for (i,j),x in a.items():
        for (k,l),y in b.items():
            if i+k<=limit:
                key=(i+k,j+l)
                out[key]=out.get(key,Q(0))+x*y
    return {key:value for key,value in out.items() if value}


def power(a,k,limit):
    out={(0,0):Q(1)}
    while k:
        if k%2:
            out=multiply(out,a,limit)
        k//=2
        if k:
            a=multiply(a,a,limit)
    return out


def series(p,q,limit):
    m=p-1
    h={(0,0):Q(1)}
    for n in range(1,limit+1):
        hp=power(h,p,n)
        rhs={}
        for j in range(min(q,n//m)+1):
            weight=(-1)**j*comb(q,j)
            for (degree,ell),value in hp.items():
                if degree+j*m==n:
                    rhs[ell]=rhs.get(ell,Q(0))+weight*value
        if n==p:
            rhs[1]=rhs.get(1,Q(0))+1
        for ell,value in rhs.items():
            if value:
                h[n,ell]=-value/(m+n)
    return h


def g1(alpha):
    return alpha*(alpha-1)/2


def g2(alpha):
    return alpha*(alpha-1)*(alpha-2)*(3*alpha-1)/24


if __name__=="__main__":
    checked=0
    for p in range(3,10):
        m=p-1
        alpha=Q(1,m)
        for q in range(7):
            h=series(p,q,max(3*m-1,2*m+2))
            a=Q(q,2*m)
            b=Q(q*(4*m-(m-3)*q),24*m*m)
            h_lambda2=-Q(m*(m+1),2*(2*m+1)**2*(3*m+2))
            assert h.get((m,0),0)==a
            assert h.get((m+1,1),0)==-Q(1,2*m+1)
            assert h.get((2*m,0),0)==b
            assert h.get((2*m+2,2),0)==h_lambda2
            for (degree,ell),value in h.items():
                assert degree>=ell*(m+1) and (degree-ell*(m+1))%m==0
            s1=g1(alpha)+a*(alpha-1)
            s2=g2(alpha)+a*(alpha-1)*g1(alpha-1)+b*(alpha-1)*(alpha-2)
            assert s1==(q+1)*g1(alpha)
            assert s2==(q+1)**2*g2(alpha)
            b1=Q(1,12)+s1
            b2=Q(1,288)+s1/12+s2
            if p==3:
                assert (b1,b2)==(-Q(3*q+1,24),Q((3*q+1)**2,1152))
            if p==4:
                assert (b1,b2)==(-Q(4*q+1,36),-Q(8*q+5,864))
            fractional=h_lambda2*(-alpha*(1+alpha)*(2+alpha))*m*m
            assert fractional==Q(p*p,2*(2*p-1)*(3*p-1))
            checked+=1
    for q in range(7):
        alpha=Q(1)
        assert Q(1,12)+(q+1)*g1(alpha)==Q(1,12)
        assert Q(1,288)+(q+1)*g1(alpha)/12+(q+1)**2*g2(alpha)==Q(1,288)
    print(f"{checked} exact p,q series checks passed, plus seven p=2 specializations.")
    print("The first and second correction formulas, semigroup support, and fractional coefficient agree.")
