"""Exact certificates for roots with at most one decimal zero."""
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent

if __name__=='__main__':
    run=json.loads((HERE/'cap7.json').read_text(encoding='utf8'))
    p=int(run['deepest_root']);h=int(run['deepest_high']);D=len(str(p));B=10**D
    assert D==run['maximum_surviving_depth']==307
    assert str(p).count('0')==1 and p*p//B==h
    assert sum(map(int,str(h)))==7
    k=34;A=2**k;B=5**k;M=10**k
    roots=sorted({a+A*((b-a)*pow(A,-1,B)%B)
                  for a in (1,A-1,A//2+1,A//2-1) for b in (1,B-1)})
    assert len(roots)==8 and all(r*r%M==1 for r in roots)
    tails=[(f'{r:034d}',f'{r:034d}'.count('0')) for r in roots]
    assert [r for r,z in tails if z<=1]==[str(5*10**33-1),str(10**34-1)]
    path=HERE.parent/'new-search'/'run385-v3-roots.txt'
    answers=sorted(int(line.split()[2]) for line in path.read_text().splitlines()
                   if line.split()[2].count('0')<=1)
    expected=[3,6,9,12,15,18,21,39,45,48,51,102,105,111,201,249,318,321,348,351,
              501,549,1011,1101,1149,1761,4899,10149,14499,375501]
    assert answers==expected
    assert all(n%10 and str(n).count('0')<=1 and sum(map(int,str(n*n)))==9 for n in answers)
    # Include the one-trailing-zero case only when explicitly requesting all positive roots.
    zero_free=[n for n in answers if '0' not in str(n)]
    all_positive=sorted(set(answers)|{10*n for n in zero_free})
    assert len(zero_free)==22 and len(all_positive)==52
    data={'maximum_surviving_prefix_digits':D,'crt_modulus_digits':34,
          'crt_roots_and_zero_counts':tails,
          'solutions_with_nonzero_last_digit':answers,
          'all_positive_solutions_including_trailing_zero':all_positive}
    (HERE/'certificates.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
    print('deepest actual witness',D,'digits, one zero, high digit weight 7')
    print('CRT zero counts',[z for r,z in tails])
    print('nonzero-last-digit solutions',len(answers),answers)
    print('including trailing-zero roots',len(all_positive))
