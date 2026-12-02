"""Check the deepest prefix witness, CRT tail list, and zero-free answer list."""
import json
from pathlib import Path


HERE=Path(__file__).resolve().parent

def weight(n):
    return sum(map(int,str(n)))

if __name__=='__main__':
    run=json.loads((HERE/'cap7.json').read_text(encoding='utf8'))
    root=int(run['deepest_root']);high=int(run['deepest_high'])
    D=len(str(root));B=10**D
    assert D==run['maximum_surviving_depth']==282
    assert '0' not in str(root) and weight(high)==7
    assert root*root//B==high
    assert root*root<(high+1)*B and (root+1)*(root+1)>high*B
    k=33;A=2**k;B=5**k;modulus=10**k
    roots=sorted({a+A*((b-a)*pow(A,-1,B)%B)
                  for a in (1,A-1,A//2+1,A//2-1) for b in (1,B-1)})
    assert len(roots)==8 and all(r*r%modulus==1 for r in roots)
    zero_free=[r for r in roots if '0' not in f'{r:033d}']
    assert zero_free==[5*10**32-1,10**33-1]
    outputs=HERE.parent/'new-search'/'run385-v3-roots.txt'
    answers=sorted(int(line.split()[2]) for line in outputs.read_text().splitlines()
                   if '0' not in line.split()[2])
    expected=[3,6,9,12,15,18,21,39,45,48,51,111,249,318,321,348,351,
              549,1149,1761,4899,14499]
    assert answers==expected
    assert all(weight(n*n)==9 for n in answers)
    data={'maximum_surviving_prefix_digits':D,
          'crt_modulus_digits':33,
          'crt_roots':[f'{r:033d}' for r in roots],
          'crt_zero_free_roots':[f'{r:033d}' for r in zero_free],
          'zero_free_solutions':answers}
    (HERE/'certificates.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
    print(json.dumps(data,indent=2))
