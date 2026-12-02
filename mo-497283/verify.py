"""Independent physical line-of-sight enumeration and polynomial comparisons."""
from itertools import combinations, product
from math import comb, factorial
from rook import corridor_polynomial, rook_polynomial, add_scaled, multiply, band_lengths


def all_subsets(items):
    items = tuple(items)
    for k in range(len(items)+1):
        yield from combinations(items,k)


def brute(board):
    board = set(board)

    def attacks(p, q):
        r,c = p
        s,d = q
        return ((r == s and all((r,j) in board for j in range(min(c,d),max(c,d)+1)))
                or (c == d and all((i,c) in board for i in range(min(r,s),max(r,s)+1))))

    coeff = []
    for rooks in all_subsets(board):
        if all(not attacks(p,q) for p,q in combinations(rooks,2)):
            while len(coeff) <= len(rooks):
                coeff.append(0)
            coeff[len(rooks)] += 1
    return coeff


def isolated_formula(h,v,p,q):
    result = []
    for s in range(min(h,v)+1):
        rows = [comb(h-s,i)*p**i for i in range(h-s+1)]
        cols = [comb(v-s,i)*q**i for i in range(v-s+1)]
        add_scaled(result, multiply(rows,cols), comb(h,s)*comb(v,s)*factorial(s), s)
    while len(result)>1 and result[-1]==0:
        result.pop()
    return result


def board(m,n,rows,cols):
    return {(r,c) for r,c in product(range(m),range(n)) if r in rows or c in cols}


if __name__ == '__main__':
    for b in all_subsets(product(range(3),repeat=2)):
        assert rook_polynomial(b) == brute(b), b
    print("Direct physical attacks versus row-state DP: all 512 subboards of 3 x 3.")

    tests = 0
    for m,n in product(range(5),repeat=2):
        for rows in all_subsets(range(m)):
            for cols in all_subsets(range(n)):
                actual = rook_polynomial(board(m,n,rows,cols))
                closed = corridor_polynomial(m,n,rows,cols)
                A = sum(min(a,n-len(cols)) for a in band_lengths(rows))
                D = sum(min(b,m-len(rows)) for b in band_lengths(cols))
                assert len(actual)-1 == min(len(rows)+D,len(cols)+A)
                assert actual == closed, (m,n,rows,cols,closed,actual)
                if (all(y-x>1 for x,y in zip(rows,rows[1:]))
                    and all(y-x>1 for x,y in zip(cols,cols[1:]))):
                    assert isolated_formula(len(rows),len(cols),n-len(cols),m-len(rows)) == actual
                tests += 1
    print("Band formula versus general DP:", tests, "row/column choices through 4 x 4.")

    rows,cols = {0,4,7},{0,3,7}
    b = board(8,8,rows,cols)
    reference = [1,39,573,4036,14325,24375,15625]
    assert len(b)==39
    assert rook_polynomial(b)==corridor_polynomial(8,8,rows,cols)==isolated_formula(3,3,5,5)==reference
    print("MO 497283: degree 6; coefficients", reference)
