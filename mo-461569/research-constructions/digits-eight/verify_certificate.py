"""Verify every finite rational and integer claim of the no-nine suffix proof."""

from fractions import Fraction as F
import json
from math import isqrt
from pathlib import Path


def interval(row):
    prefix=row["prefix"]
    assert prefix.isdigit() and "9" not in prefix
    places=row["places"]
    assert places>=0
    return (F(int(prefix))+F(8,9))/10**places,F(int(prefix)+1,10**places)


def finite_square(c,a,b):
    value=100*(10**a+10**b)+c
    root=isqrt(value)
    return root if root*root==value else None


if __name__ == "__main__":
    path=Path(__file__).with_name("prefix-gaps.json")
    data=json.loads(path.read_text(encoding="utf8"))
    cutoff=data["odd_gap_cutoff"]
    h_cut=data["odd_h_cutoff"]
    delta=F(25,10**(2*h_cut+2))
    rows=data["odd_rows"]
    assert [row["gap"] for row in rows]==list(range(cutoff+1))
    for row in rows:
        value=10+F(10)**(1-row["gap"])
        low,high=interval(row)
        assert low*low<value<value+delta<high*high
    low,high=interval(data["odd_tail"])
    assert low*low<10<10+F(1,10**cutoff)+delta<high*high
    squares={16:[],25:[]}
    checks=0
    for c in squares:
        for h in range(h_cut):
            a=2*h+1
            for b in range(a+1):
                checks+=1
                root=finite_square(c,a,b)
                if root is not None:
                    squares[c].append((a,b,root))
    for row in data["even_rows"]:
        d=row["gap"]
        assert d in (0,1)
        value=1+F(10)**(-d)
        low,high=interval(row)
        h_cut=row["h_cutoff"]
        assert low*low<value<value+F(25,10**(2*h_cut+2))<high*high
        for c in squares:
            for h in range(d+1,h_cut):
                a=2*h
                b=2*h-d
                checks+=1
                root=finite_square(c,a,b)
                if root is not None:
                    squares[c].append((a,b,root))
    # Uniform even-gap bound. Let x=10^-d<=1/100, d>=2.
    # The negative linear coefficient dominates the positive quadratic term.
    assert F(49,50)+F(49,100)**2*F(1,100)<1
    assert F(1,400)<F(1,4)
    assert F(49,100)>F(22,45)
    assert squares[16]==[]
    assert squares[25]==[(1,1,45)]
    print(f"odd finite gap rows = {len(rows)}, tail cutoff = {cutoff+1}")
    print(f"even finite gap rows = {len(data['even_rows'])}")
    print(f"small exponent pairs checked, including both constants = {checks}")
    print(f"constant 16 roots = {squares[16]}")
    print(f"constant 25 exceptional roots = {squares[25]}")
