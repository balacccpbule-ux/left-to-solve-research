"""Exact rational verification of the forbidden-gap table."""

from fractions import Fraction as F


def check(prefix, places, lower, upper):
    a=(F(prefix)+F(4,9))/10**places
    b=F(prefix+1,10**places)
    assert a*a<lower<upper<b*b,(prefix,places,a*a,lower,upper,b*b)


if __name__ == "__main__":
    check(1,0,F(21,10),F(211,100))
    check(141,2,F(2001,1000),F(2011,1000))
    check(14142,4,F(20001,10000),F(200011,100000))
    check(141421,5,F(200001,100000),F(2000011,1000000))
    check(1414213,6,F(2),F(20000011,10000000))
    check(31,1,F(10),F(1021,100))
    check(3,0,F(12),F(1200001,100000))
    check(3331,3,F(111,10),F(1110001,100000))
    check(331,2,F(11),F(1101001,100000))
    assert F(10,21)>F(4,9)
    assert F(20,21)>F(4,9)
    assert F(20)>F(40,9)**2
    print("all nine forbidden-gap rows and final rational inequalities verified")
