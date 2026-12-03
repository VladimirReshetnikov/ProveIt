from lagrange import MaskedGapIndex
from collections import Counter
import json, random
R=random.Random(34914);checks=Counter();activity=Counter()
for dense in (False,True):
    for n,d in ((1,1),(2,5),(4,9),(6,11)):
        for h,k,B in ((1,1,1),(2,3,2),(3,4,3),(5,2,7)):
            rows=[[R.randrange(3) for _ in range(d)] for _ in range(n)]
            ds=MaskedGapIndex(rows,h,k,B,dense)
            for step in range(75):
                i,a,val=R.randrange(n),R.randrange(d),R.randrange(5)
                ds.assign(i,a,val);rows[i][a]=val
                i,j=R.randrange(n),R.randrange(n)
                lo,hi=sorted((R.randrange(-d-1,d+2),R.randrange(-d-1,d+2)))
                pairs=[(a,b,rows[i][a]*rows[j][b]) for a in range(d) for b in range(d)
                       if lo<=b-a<=hi and rows[i][a] and rows[j][b]]
                assert ds.report_pairs(i,j,lo,hi)==pairs;checks['pair_reports']+=1
                mass=sum(w for a,b,w in pairs)
                for I in ds.intervals:
                    l,r=I
                    expected=sum(w for a,b,w in pairs if l<=a<r)
                    assert ds.count_mask(I,i,j,lo,hi)==expected;checks['masked_counts']+=1
                    t=R.randrange(-d,d+1)
                    assert ds.base_cdf(i,j,t,I)==sum(ds.base[i][a]*ds.base[j][b] for a in range(l,r) for b in range(d) if b-a<=t)
                    checks['masked_base_counts']+=1
                if mass:
                    for rank in (1,mass,R.randint(1,mass)):
                        rem=rank
                        for a,b,w in pairs:
                            rem-=w
                            if rem<=0:
                                assert ds.select_pair(i,j,lo,hi,rank)==(a,b);checks['pair_selects']+=1;break
                for rank in (0,mass+1):
                    try:ds.select_pair(i,j,lo,hi,rank)
                    except IndexError:checks['invalid_pair_rank']+=1
                    else:raise AssertionError('invalid rank')
                if step%17==0:ds.audit();checks['invariant_audits']+=1
            activity.update(ds.stats)
print(json.dumps({'seed':34914,'checks':dict(checks),'sum_of_check_groups':sum(checks.values()),'activity_summed_over_runs':dict(activity),'status':'PASS'},indent=2,sort_keys=True))
