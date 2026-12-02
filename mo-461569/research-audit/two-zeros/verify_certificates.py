"""Check the CRT table and final certificates for at most two decimal zeros."""
import json
from pathlib import Path
HERE=Path(__file__).resolve().parent


def digitsum(n):
    return sum(map(int,str(n)))

if __name__=='__main__':
    D=54;A=2**D;B=5**D;M=10**D
    tails=sorted({a+A*((b-a)*pow(A,-1,B)%B)
                  for a in (1,A-1,A//2+1,A//2-1) for b in (1,B-1)})
    table=[(f'{r:054d}',f'{r:054d}'.count('0')) for r in tails]
    assert len(tails)==8 and all(r*r%M==1 for r in tails)
    assert [z for _,z in table]==[53,4,4,0,52,3,4,0]
    assert [r for r,z in table if z<=2]==[str(5*10**53-1),str(10**54-1)]
    report={'crt_modulus_digits':54,'crt_roots_and_zero_counts':table}
    runfile=HERE/'cap7.json'
    if runfile.exists():
        run=json.loads(runfile.read_text(encoding='utf8'))
        assert run['maximum_zeros']==2 and not run['target_survives']
        last=run['maximum_surviving_depth']
        p=int(run['deepest_root']);h=int(run['deepest_high'])
        scale=10**last
        assert len(str(p))==last and str(p).count('0')<=2 and digitsum(h)==7
        assert p*p<(h+1)*scale and (p+1)*(p+1)>h*scale
        assert last+1>54
        if last>385:
            supplemental=json.loads((HERE/'actual386to512.json').read_text(encoding='utf8'))
            assert supplemental['minimum_root_digits']==386
            assert supplemental['maximum_root_digits']>=last
            assert supplemental['maximum_zeros']==2 and not supplemental['solutions']
        path=HERE.parent/'new-search'/'run385-v3-roots.txt'
        answers=sorted(int(line.split()[2]) for line in path.read_text().splitlines()
                       if line.split()[2].count('0')<=2)
        assert len(answers)==37 and all(n%10 and digitsum(n*n)==9 for n in answers)
        one_zero=[n for n in answers if str(n).count('0')<=1]
        zero_free=[n for n in answers if '0' not in str(n)]
        positive=sorted(set(answers)|{10*n for n in one_zero}|{100*n for n in zero_free})
        assert len(positive)==89
        report.update({'maximum_surviving_prefix_digits':last,
                       'deepest_witness_is_actual_root':p*p//scale==h,
                       'solutions_with_nonzero_last_digit':answers,
                       'all_positive_solutions_including_trailing_zero':positive})
    (HERE/'certificates.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8')
    print(json.dumps(report,indent=2))
