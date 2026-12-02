"""Exact rational checks of the Puiseux recurrence and transfer corrections.

Only Python's standard library is used. Dictionary keys give the degrees
in tau and lambda. The numerical radius is not needed for these identities.
"""

from fractions import Fraction as Q


def multiply(a,b,degree):
    result={}
    for (i,j),x in a.items():
        for (k,l),y in b.items():
            if i+k<=degree:
                key=(i+k,j+l)
                result[key]=result.get(key,Q(0))+x*y
    return {key:value for key,value in result.items() if value}


def recurrence(degree):
    h={(0,0):Q(1)}
    coefficients={}
    for n in range(1,degree+1):
        square=multiply(h,h,n)
        fourth=multiply(square,square,n)
        rhs={}
        for (i,j),c in fourth.items():
            if i==n:
                rhs[j]=rhs.get(j,Q(0))+c
            if i==n-3:
                rhs[j]=rhs.get(j,Q(0))-c
        if n==4:
            rhs[1]=rhs.get(1,Q(0))+1
        coefficient={j:-c/(n+3) for j,c in rhs.items() if c}
        coefficients[n]=coefficient
        h.update({(n,j):c for j,c in coefficient.items()})
    return coefficients


if __name__=="__main__":
    expected={1:{},2:{},3:{0:Q(1,6)},4:{1:-Q(1,7)},5:{},
              6:{0:Q(1,18)},7:{1:-Q(1,35)},8:{2:-Q(6,539)},9:{0:Q(7,324)}}
    coefficients=recurrence(9)
    assert coefficients==expected,coefficients
    alpha=Q(1,3)
    first=alpha*(alpha-1)/2
    second=alpha*(alpha-1)*(alpha-2)*(3*alpha-1)/24
    h3_ratio=Q(1,6)*Q(-2,3)
    h3_first=Q(-2,3)*Q(-5,3)/2
    h6_ratio=Q(1,18)*Q(10,9)
    ordinary_first=first+h3_ratio
    ordinary_second=second+h3_ratio*h3_first+h6_ratio
    assert ordinary_first==-Q(2,9)
    assert ordinary_second==0
    egf_first=ordinary_first+Q(1,12)
    egf_second=ordinary_second+ordinary_first*Q(1,12)+Q(1,288)
    assert (egf_first,egf_second)==(-Q(5,36),-Q(13,864))
    fractional=-Q(6,539)*-Q(28,27)
    assert fractional==Q(8,693)
    assert 9*fractional==Q(8,77)
    print("Puiseux coefficients through degree nine verified.")
    print("Ordinary coefficient corrections",ordinary_first,ordinary_second)
    print("EGF coefficient corrections",egf_first,egf_second)
    print("n^(-8/3) coefficient = (8/77) r^2 (3r^2)^(2/3) Gamma(1/3)/Gamma(2/3)")
