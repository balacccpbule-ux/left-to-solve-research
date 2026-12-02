"""Validate every output root and compare against explicit known families."""
import argparse,csv,hashlib,json
from pathlib import Path

EXCEPTIONS={9,18,39,45,48,249,318,321,348,351,549,1149,1761,4899,10149,14499,375501}

def weight(n):
    return sum(map(int,str(n)))

def validate(prefix,digits,cut_offset=0):
    roots_path=Path(str(prefix)+'-roots.txt')
    count_path=Path(str(prefix)+'-counts.tsv')
    by_digit={d:{'H':0,'L':0} for d in range(1,digits+1)}
    roots=set()
    for line in roots_path.read_text().splitlines():
        side,d,n=line.split();d=int(d);n=int(n)
        if side not in ('H','L') or len(str(n))!=d or not 1<=d<=digits or n%10==0:
            raise AssertionError(('invalid root record',line))
        if n in roots or weight(n*n)!=9:
            raise AssertionError(('duplicate or invalid square',line))
        h,l=divmod(n*n,10**(d+cut_offset))
        if d>1 and (weight(h)<=4)!=(side=='H'):
            raise AssertionError(('incorrect half assignment',line))
        roots.add(n);by_digit[d][side]+=1
    count_rows=list(csv.DictReader(count_path.open(),delimiter='\t'))
    assert len(count_rows)==digits
    for row in count_rows:
        d=int(row['digits'])
        assert int(row['high'])==by_digit[d]['H']
        assert int(row['low'])==by_digit[d]['L']
        assert int(row['total'])==sum(by_digit[d].values())
    powers=[10**e for e in range(digits)]
    regular={p+q+1 for i,p in enumerate(powers) for q in powers[i:]}
    regular|={5*p+1 for p in powers}|{p+5 for p in powers}
    assert regular<=roots
    exceptional=roots-regular
    assert exceptional==EXCEPTIONS
    if digits<=6:
        direct={n for n in range(1,10**digits) if n%10 and weight(n*n)==9}
        assert direct==roots
    canonical=hashlib.sha256()
    for root in sorted(roots):
        canonical.update((str(root)+'\n').encode('ascii'))
    result={'canonical_roots_sha256':canonical.hexdigest(),
            'canonical_roots_format':'integer ascending; decimal ASCII; one LF after every root',
            'digits':digits,'total_roots':len(roots),'regular_roots':len(regular),
            'exceptions':sorted(exceptional),'high_roots':sum(x['H'] for x in by_digit.values()),
            'low_roots':sum(x['L'] for x in by_digit.values()),
            'files':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (roots_path,count_path)}}
    Path(str(prefix)+'-verified.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('prefix',type=Path);p.add_argument('digits',type=int)
    p.add_argument('--cut-offset',type=int,default=0)
    a=p.parse_args();validate(a.prefix,a.digits,a.cut_offset)
