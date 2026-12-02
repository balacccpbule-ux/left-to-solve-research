"""Generate exact rational prefix gaps for the two sparse-square suffixes."""

from fractions import Fraction as F
import json
from math import isqrt
from pathlib import Path


def first_nine_gap(value):
    for places in range(1,301):
        root=isqrt(value.numerator*10**(2*places)//value.denominator)
        if root%10==9:
            prefix=root//10
            width=places-1
            low=(F(prefix)+F(8,9))/10**width
            high=F(prefix+1,10**width)
            assert low*low<value<high*high
            return {"prefix":str(prefix),"places":width}
    raise RuntimeError("No short prefix containing nine was found")


def upper(gap):
    return F(int(gap["prefix"])+1,10**gap["places"])


if __name__ == "__main__":
    baseline=first_nine_gap(F(10))
    cutoff=0
    while 10+F(1,10**cutoff)>=upper(baseline)**2:
        cutoff+=1
    rows=[]
    for d in range(cutoff+1):
        row={"gap":d,**first_nine_gap(10+F(10)**(1-d))}
        rows.append(row)
    margin=min([upper(row)**2-(10+F(10)**(1-row["gap"])) for row in rows]+
               [upper(baseline)**2-(10+F(1,10**cutoff))])
    odd_h=0
    while F(25,10**(2*odd_h+2))>=margin:
        odd_h+=1
    even=[]
    for d,value in [(0,F(2)),(1,F(11,10))]:
        row={"gap":d,**first_nine_gap(value)}
        h=0
        while F(25,10**(2*h+2))>=upper(row)**2-value:
            h+=1
        row["h_cutoff"]=h
        even.append(row)
    certificate={"odd_gap_cutoff":cutoff,"odd_h_cutoff":odd_h,
                 "odd_tail":baseline,"odd_rows":rows,"even_rows":even}
    destination=Path(__file__).with_name("prefix-gaps.json")
    destination.write_text(json.dumps(certificate,indent=2)+"\n",encoding="utf8")
    print(f"odd gaps 0..{cutoff}; all larger gaps use the tail row")
    print(f"odd h cutoff {odd_h}; even cutoffs {[row['h_cutoff'] for row in even]}")
