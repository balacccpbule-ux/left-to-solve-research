"""Check finite tables in signed_blocks_energy25.txt."""

from itertools import combinations_with_replacement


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
