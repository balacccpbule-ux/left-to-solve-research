from itertools import groupby

EXCEPTIONS = (9,18,39,45,48,249,318,321,348,351,549,1149,1761,4899,
              10149,14499,375501)

def sum_digits(n):
    return sum(map(int,str(n)))

def rising_square(m):
    digits = str(m*m)
    return (all(a<=b for a,b in zip(digits,digits[1:]))
            and (len(digits)==1 or digits[-2]<digits[-1]))

def main():
    for m in range(1,100000):
        if m%10:
            assert (sum_digits(9*m*m)==9) == rising_square(m)
    assert [x for x in EXCEPTIONS if len(list(groupby(str(x)))) > 4] == [10149,375501]
    print("Borrow criterion checked on 90000 normalized roots below 100000")
    assert [x for x in EXCEPTIONS if sum_digits(x)==12] == [39,48,318]
    assert [x for x in EXCEPTIONS if sum_digits(x)==15] == [249,348,1149,1761,10149]
    shortfalls = []
    for runs in range(1,10):
        covered = (24+runs)//2
        missed = sum(max(0,2*j-1-covered) for j in range(1,11))
        assert missed>9-runs
        shortfalls.append(missed)
    print("Uncovered cells for 1 through 9 runs:",shortfalls)
    for n in EXCEPTIONS:
        C = (sum_digits(n)**2-9)//9
        assert len(str(n))-1 <= 65*(C//2)+64
    print("Exceptional roots of weights 12 and 15:", [n for n in EXCEPTIONS if sum_digits(n) in (12,15)])

if __name__=="__main__":
    main()
