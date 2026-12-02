"""Check finite tables in signed_blocks_energy25.txt."""

from itertools import combinations_with_replacement
from math import isqrt


def weight(value):
    return sum(map(int, str(value)))


if __name__ == "__main__":
    pairs = [(a,b) for a,b in combinations_with_replacement(range(1,6),2)
             if a*a+b*b <= 25]
    solutions = [(a,b) for a,b in pairs
                 if weight(a*a)+weight(2*a*b)+weight(b*b) == 9]
    assert solutions == [(1,2)]
    outer = [(a,b,weight(2*a*b)) for a,b in pairs if a*a+b*b <= 24]
    assert min(w for _,_,w in outer) == 2
    assert max(weight(i) for i in range(26)) == 10
    assert [i for i in range(26) if weight(i)==10] == [19]
    assert min(weight(4*i) for i in range(1,5)) == 3
    assert all(5**(2*i+1) > 10**(i+1) for i in range(1,25))
    print("two-term coefficients:",solutions)
    print("outer coefficient minimum weight:",min(w for _,_,w in outer))
    print("negative block equality: c=20, block=80")
    pairs38 = [(a,b) for a,b in combinations_with_replacement(range(1,7),2)
               if a*a+b*b <= 38]
    solutions38 = [(a,b) for a,b in pairs38
                   if weight(a*a)+weight(2*a*b)+weight(b*b) == 9]
    assert solutions38 == [(1,2),(1,5)]
    assert [a for a in range(1,7) if weight(a*a)==9] == [3,6]
    negative = [d for d in range(62,100) if weight(d)<=8]
    assert negative == [62,70,71,80]
    for d in (62,71,80):
        for i in (1,2):
            value = d * 100**i + 1
            assert isqrt(value)**2 != value
    outer38 = [(b,c) for b,c in combinations_with_replacement(range(1,6),2)
               if 2+b*b+c*c <= 38 and (2*b)%10 + (2*c)%10 <= 4]
    assert outer38 == [(1,1),(1,5),(2,5)]
    assert {n*n%99 for n in range(-8,9) if n%3==0} == {0,9,36}
    print("energy 38 two-term coefficients:",solutions38)
    print("energy 38 negative blocks:",negative)
    print("energy 38 next-to-end pairs:",outer38)
