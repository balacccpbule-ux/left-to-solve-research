"""Independent bounded-zero prefix verification using direct square bounds."""
import argparse
import json
import time
from concurrent.futures import ProcessPoolExecutor
from math import isqrt
from pathlib import Path

TARGET=None
TEN=None
MAX_ZEROS=None

def initialize(target,max_zeros):
    global TARGET,TEN,MAX_ZEROS
    MAX_ZEROS=max_zeros
    TARGET=target
    TEN=[10**k for k in range(2*target+1)]

def close_zeros(p,high,k):
    start=high*TEN[2*TARGET-k]
    end=start+TEN[TARGET]-1
    scale=TEN[TARGET-k]
    lower=max(isqrt(start),p*scale)
    upper=min(isqrt(end),(p+1)*scale-1)
    return any(str(n).count('0')<=MAX_ZEROS for n in range(lower,upper+1))

def expand(state):
    p,high,free,k,zeros=state
    B=TEN[k+1]
    for digit in range(10):
        if digit==0 and zeros==MAX_ZEROS:continue
        root=10*p+digit
        square=root*root
        # Every possible next high square prefix is obtained directly, without R.
        first=max(10*high,square//B)
        last=min(10*high+free,((root+1)*(root+1)-1)//B)
        for h in range(first,last+1):
            yield (root,h,free-(h-10*high),k+1,zeros+(digit==0))

def visit(state):
    pending=[state]
    visited=zero=survivors=0
    while pending:
        p,high,free,k,zeros=pending.pop()
        visited+=1
        if k==TARGET:
            survivors+=1
        elif not free:
            zero+=1
            survivors+=close_zeros(p,high,k)
        else:
            pending.extend(expand((p,high,free,k,zeros)))
    return visited,zero,survivors

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--digits',type=int,default=308)
    parser.add_argument('--cap',type=int,default=7)
    parser.add_argument('--max-zeros',type=int,default=1)
    parser.add_argument('--workers',type=int,default=6)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    if args.digits<6 or not 0<=args.cap<=9 or args.workers<1 or not 0<=args.max_zeros<=2:parser.error('invalid arguments')
    initialize(args.digits,args.max_zeros)
    beginning=time.perf_counter()
    frontier=[(p,h,args.cap-h,1,0) for p in range(1,10) for h in range(args.cap+1)
              if p*p<(h+1)*10 and (p+1)*(p+1)>h*10]
    visited=zero=survivors=0
    pending=frontier
    frontier=[]
    # Dispatch after enough digit budget is spent, preventing one sqrt-prefix
    # from holding almost all the work in a single process.
    while pending:
        state=pending.pop()
        p,h,free,k,zeros=state
        if free<=4:
            frontier.append(state)
            continue
        visited+=1
        if k==TARGET:
            survivors+=1
        else:
            pending.extend(expand(state))
    with ProcessPoolExecutor(max_workers=args.workers,initializer=initialize,initargs=(args.digits,args.max_zeros)) as pool:
        for a,b,c in pool.map(visit,frontier,chunksize=1):
            visited+=a;zero+=b;survivors+=c
    result={'target_digits':args.digits,'digit_sum_cap':args.cap,'maximum_zeros':args.max_zeros,'workers':args.workers,
            'explicit_states_visited':visited,'zero_budget_branches':zero,
            'surviving_target_states':survivors,'elapsed_seconds':time.perf_counter()-beginning}
    args.output.write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
    print(json.dumps(result,indent=2))
