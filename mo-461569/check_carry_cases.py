"""Reproduce the finite case tables used in the one-carry argument."""

from itertools import accumulate, product


EXCEPTIONS = [9, 18, 39, 45, 48, 249, 318, 321, 348, 351, 549, 1149,
              1761, 4899, 10149, 14499, 375501]


def weight(value):
    return sum(map(int, str(value)))


def four_term_bound(gaps):
    positions = (0, *accumulate(gaps))
    terms = list(zip(positions, (1, 5, 5, 1)))
    coefficients = {}
    for (i, a), (j, b) in product(terms, repeat=2):
        coefficients[i+j] = coefficients.get(i+j, 0) + a*b
    return sum(1+(c-1)%9 for c in coefficients.values())


def check_cuts():
    found = []
    for root in EXCEPTIONS:
        for k in range(1, len(str(root))):
            a, b = divmod(root, 10**k)
            terms = [a*a*10**(2*k), 2*a*b*10**k, b*b]
            # Standardized summands are already formed. Add their digits column by column.
            carries, incoming = [], 0
            for j in range(len(str(root*root))+1):
                outgoing = (incoming+sum(t//10**j%10 for t in terms))//10
                carries.extend([j]*outgoing)
                incoming = outgoing
            if len(carries) == 1:
                untouched = a*a if carries[0] < 2*k else b*b
                found.append((root,k,weight(untouched)))
    return found


if __name__ == "__main__":
    gaps = [(1,1,1), (1,2,1), (1,1,2), (1,1,3), (2,1,1),
            (3,1,1), (1,2,3), (3,2,1), (1,2,4)]
    bounds = [four_term_bound(g) for g in gaps]
    assert bounds == [27]*9
    small = [y for y in range(1,32) if y%3 and y%5 and
             sum(c!="0" for c in str(y*y)) <= 2]
    assert small == [1,2,4,7,8]
    assert [x for x in range(1,32) if x%10 and weight(x*x)==4] == [2,11]
    assert all((5**e-3)**2>9*10**e+9 for e in range(3,10))
    assert (5**67-4)**2>5*10**90
    assert (5**4-1)**2>21*10**4+1
    cuts = check_cuts()
    assert cuts == [(18,1,1),(45,1,7),(321,1,1),(351,1,1)]
    print("four-term bounds",bounds)
    print("eligible small roots",small)
    print("(root, cut from right, untouched weight)",cuts)
