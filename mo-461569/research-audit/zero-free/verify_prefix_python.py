"""Independent zero-free prefix verification using direct square bounds."""
import argparse
import json
import time
from concurrent.futures import ProcessPoolExecutor
from math import isqrt
from pathlib import Path

TARGET=None
TEN=None

def initialize(target):
    global TARGET,TEN
    TARGET=target
    TEN=[10**k for k in range(2*target+1)]

def close_zeros(p,high,k):
    start=high*TEN[2*TARGET-k]
    end=start+TEN[TARGET]-1
    scale=TEN[TARGET-k]
    lower=max(isqrt(start),p*scale)
    upper=min(isqrt(end),(p+1)*scale-1)
    return any('0' not in str(n) for n in range(lower,upper+1))

def expand(state):
    p,high,free,k=state
    B=TEN[k+1]
    for digit in range(1,10):
        root=10*p+digit
        square=root*root
        # Every possible next high square prefix is obtained directly, without R.
        first=max(10*high,square//B)
        last=min(10*high+free,((root+1)*(root+1)-1)//B)
        for h in range(first,last+1):
            yield (root,h,free-(h-10*high),k+1)

def visit(state):
    pending=[state]
    visited=zero=survivors=0
    while pending:
        p,high,free,k=pending.pop()
        visited+=1
        if k==TARGET:
            survivors+=1
        elif not free:
            zero+=1
            survivors+=close_zeros(p,high,k)
        else:
            pending.extend(expand((p,high,free,k)))
    return visited,zero,survivors

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--digits',type=int,default=283)
    parser.add_argument('--cap',type=int,default=7)
    parser.add_argument('--workers',type=int,default=6)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    if args.digits<6 or not 0<=args.cap<=9 or args.workers<1:parser.error('invalid arguments')
    initialize(args.digits)
    beginning=time.perf_counter()
    frontier=[(p,h,args.cap-h,1) for p in range(1,10) for h in range(args.cap+1)
              if p*p<(h+1)*10 and (p+1)*(p+1)>h*10]
    visited=zero=survivors=0
    for depth in range(1,5):
        following=[]
        for state in frontier:
            p,h,free,k=state
            visited+=1
            if not free:
                zero+=1
                survivors+=close_zeros(p,h,k)
            else:
                following.extend(expand(state))
        frontier=following
    with ProcessPoolExecutor(max_workers=args.workers,initializer=initialize,initargs=(args.digits,)) as pool:
        for a,b,c in pool.map(visit,frontier,chunksize=8):
            visited+=a;zero+=b;survivors+=c
    result={'target_digits':args.digits,'digit_sum_cap':args.cap,'workers':args.workers,
            'explicit_states_visited':visited,'zero_budget_branches':zero,
            'surviving_target_states':survivors,'elapsed_seconds':time.perf_counter()-beginning}
    args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
    print(json.dumps(result,indent=2))
