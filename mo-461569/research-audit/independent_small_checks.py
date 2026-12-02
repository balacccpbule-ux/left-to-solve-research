from itertools import product
from pathlib import Path

N=1_000_000
w=bytearray(N+1)
for n in range(1,N+1):w[n]=w[n//10]+n%10

def weight(n):
    s=0
    while n:
        n,c=divmod(n,N)
        s+=w[c]
    return s

expected={9,18,39,45,48,249,318,321,348,351,549,1149,1761,4899,10149,14499,375501}
def regular(n):
    s=str(n).replace('0','')
    return sum(map(int,s))==3 or sorted(s)==['1','5'] or n==6

roots=[];carry=[];bad=[]
for n in range(1,N):
    if n%10==0 or weight(n*n)!=9:continue
    roots.append(n)
    if not regular(n):bad.append(n)
    p=10
    while p<=n:
        a,b=divmod(n,p)
        c=(weight(a*a)+weight(2*a*b)+weight(b*b)-9)//9
        if c==1:carry.append((n,p))
        p*=10
assert set(bad)==expected,bad
assert carry==[(18,10),(45,10),(321,10),(351,10)],carry

# Independent broad finite check of the polynomial argument.
powers={1,10,100}
poly=[]
for a,b,c in product(range(1,251),repeat=3):
    if w[a*a]+weight(2*a*b)+weight(b*b+2*a*c)+weight(2*b*c)+w[c*c]==9:
        assert a in powers and b in powers and c in powers,(a,b,c)
        poly.append((a,b,c))
assert len(poly)==27
print('checked all roots below 10^6, exceptions=',bad)
print('one-carry cuts=',carry)
print('AP coefficient triples in [1,250]^3=',len(poly),'all three powers of ten')
