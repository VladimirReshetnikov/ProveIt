#!/usr/bin/env python3
"""Finite exact checks. No claim to verify the single-fold theorem or limits."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from pathlib import Path
import json, random
from compiler import Compiler, tuples_at_most

ROOT = Path(__file__).parent


def exact_floor(n, x, divisor):
    """floor(2^(n*x)/divisor), x a nonnegative rational."""
    p, k = x.numerator, x.denominator
    target = 1 << (n*p)
    lo, hi = 0, 1 << ((n*p+k-1)//k + 1)
    while hi-lo > 1:
        m = (hi+lo)//2
        if (m*divisor)**k <= target:
            lo = m
        else:
            hi = m
    assert (lo*divisor)**k <= target < ((lo+1)*divisor)**k
    return lo


def baseline(n):
    return 1+(1 << n)//(n+1)**2


def alpha_of(s):
    return sum((F(1,4**(k+1)) for k in s), F(0))


def check_compiler():
    spec = json.loads((ROOT/'example.json').read_text())
    c = Compiler(spec['variables'], spec['terms'])
    assert c.evaluate(c.canonical((0,0,0),s=0,t=0)) == (0,0)
    assert c.evaluate(c.canonical((0,0,0),s=0,t=1)) == (0,1)
    ntested = valid = altered = 0
    for u in range(8):
        vcount = 0
        for j,w in product(range(u*u+2), repeat=2):
            vec = c.canonical((u,j,w))
            q,h = c.evaluate(vec)
            assert (q==0) == (u*u==j+w)
            ntested += 1
            if q==0:
                assert h==u+2
                vcount += 1
                for k in range(5,len(vec)):
                    bad=list(vec); bad[k]+=1
                    q2,h2=c.evaluate(tuple(bad))
                    assert q2>0 and h2>=2*(1+sum(bad))
                    altered+=1
        assert vcount==u*u+1
        valid+=vcount
    rng = random.Random(9126)
    for _ in range(5000):
        vec=tuple(rng.randrange(4) for _ in c.names)
        q,h=c.evaluate(vec)
        if q:
            assert h>=2*(1+sum(vec))
        else:
            assert (vec[0],vec[1]) in ((0,0),(0,1),(1,0))
    # Exact invalid spectrum up to E. Larger coordinates are ruled out by
    # the proved cutoff, not by an arbitrary truncation of valid witnesses.
    E=14
    counts=c.invalid_counts(E)
    visited=sum(1 for _ in tuples_at_most(E//2-1,len(c.names)))
    total = {0:1,1:1}
    for m in range(2,E+1):
        total[m]=counts[m]+(m-2)**2+1
    # Cross-check a separate bounded enumeration for smaller E with a
    # larger invalid radius than necessary.
    E2=8; cross=Counter()
    for v in tuples_at_most(E2//2,len(c.names)):
        q,h=c.evaluate(v)
        if q and h<=E2: cross[h]+=1
    assert cross==Counter({m:k for m,k in counts.items() if m<=E2})
    return {'toy_modes':len(c.names),'canonical_tuples':ntested,
            'valid_tuples':valid,'wire_corruptions':altered,'random_tuples':5000,
            'invalid_cutoff':E,'enumerated_cutoff_tuples':visited,
            'toy_invalid_multiplicities':dict(sorted(counts.items())),
            'toy_full_multiplicities':total}


def check_boundary():
    # Delayed finite enumeration. These are decidable examples, not a halting set.
    discoveries={2:[4],5:[0],15:[7,2],31:[1],55:[3]}
    seen=set(); old=0; cumulative=F(0); nonzero=[]
    for n in range(1,101):
        seen.update(discoveries.get(n,[]))
        al=alpha_of(seen)
        k=(al*(1<<n)).numerator//(al*(1<<n)).denominator
        c=k-2*old
        assert 0<=c<=F(1<<n,3)
        cumulative+=F(c,1<<n)
        assert cumulative==F(k,1<<n)
        assert cumulative<=al and al-cumulative<F(1,1<<n)
        if c: nonzero.append(n)
        old=k
    assert cumulative==alpha_of(seen)
    # Exact digit separation; approximate alpha from both sides within
    # weight/8 and use the proof's 2/3 threshold.
    decoded=set(); exact=alpha_of(seen)
    for j in range(20):
        w=F(1,4**(j+1))
        r=exact-alpha_of(decoded)
        assert ((r-w/8)>2*w/3)==(j in seen)
        assert ((r+w/8)>2*w/3)==(j in seen)
        if r>2*w/3: decoded.add(j)
    assert decoded==seen
    # Check the baseline's analytic tail upper bound against finite tails.
    for N in (1,3,10,20,40):
        tail=sum((F(baseline(n),1<<n) for n in range(N+1,150)),F(0))
        assert tail<=F(1,1<<N)+F(1,N+1)
    count=0
    for n in range(1,33):
        for x in (F(0),F(1,3),F(3,2),F(2)):
            a=1+exact_floor(n,x,(n+1)**2)
            # Exact upper floor comparisons in exact_floor.
            assert a>=1
            count+=1
    return {'telescoping_steps':100,'nonzero_increment_stages':nonzero,
            'sample_alpha':str(exact),'base_four_digits_decoded':20,
            'baseline_tail_checks':5,'rational_power_floor_checks':count}


def check_fin():
    # Uniform FIN reduction for a finite and an unbounded event stream.
    report={}
    for label,events in [('finite',{2,7,14}),('growing',set(range(3,41,3)))]:
        sum1=F(0); sum2=F(0); count=0
        for n in range(1,41):
            I=int(n in events); count+=I
            d=baseline(n)
            a=d+(1<<n)*I
            tilde=d+(1<<(2*n))*I
            sum1+=F(a-d,1<<n)
            sum2+=F(tilde-d,1<<(2*n))
            assert sum1==count and sum2==count
            assert a<=1+(1<<(n+1))
            assert tilde<=1+(1<<n)+(1<<(2*n))
        report[label]={'events_in_40_stages':count,'excess_boundary_sum':str(sum1)}
    return report


def check_limsup_scheduler():
    # Finite-grid toy D: q<=5/8 has unbounded progress, q>5/8
    # has a finite obstruction at k=i%3. This tests event logic only.
    grid=[F(1),F(0),F(1,2),F(3,4),F(5,8),F(1,4),F(7,8),F(3,8)]
    pmax=lambda i,s: s if grid[i-1]<=F(5,8) else min(s,i%3)
    used=set(); out=[]
    for s in range(1,121):
        eligible=[]
        for i in range(1,min(len(grid),s)+1):
            for k in range(1,s+1):
                if (i,k) in used: continue
                if all(pmax(j,s)>=max(i,k) for j in range(1,i+1) if grid[j-1]<=grid[i-1]):
                    eligible.append((i,k))
        if eligible:
            i,k=min(eligible,key=lambda t:(sum(t),t))
            used.add((i,k)); out.append(grid[i-1])
        else: out.append(F(0))
    assert max(out[-60:])==F(5,8)
    return {'stages':120,'max_final_60':str(max(out[-60:])),
            'test_grid':'finite; not a test of noncomputable limsups'}


if __name__=='__main__':
    report={'scope':'finite exact examples only, not a proof of the imported input or any infinite limit',
            'compiler':check_compiler(),'boundary':check_boundary(),
            'FIN':check_fin(),'limsup_scheduler':check_limsup_scheduler(),
            'status':'all assertions passed'}
    (ROOT/'verification.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))
