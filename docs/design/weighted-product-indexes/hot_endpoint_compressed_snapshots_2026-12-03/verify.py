"""Seeded exact checks of mixed and lagged index, interval extension and exponents."""
import random, json
from collections import Counter
from fractions import Fraction as F
from reference import MixedIndex, RangeIndex, LaggedIndex


def brute(A,B,w,i,j,l=0,r=None):
    if r is None: r=len(w)
    return sum(A[i][k]*w[k]*B[k][j] for k in range(l,r))


def run():
    rng=random.Random(20261203)
    counts=Counter()
    for trial in range(72):
        n=rng.randint(2,12); d=rng.randint(1,17)
        b=rng.randint(1,d); h=rng.randint(1,2*n+1)
        A=[[rng.randint(-8,8) for k in range(d)] for i in range(n)]
        B=[[rng.randint(-8,8) for j in range(n)] for k in range(d)]
        w=[rng.randint(-8,8) for k in range(d)]
        mix=MixedIndex(A,B,w,b,h); lag=LaggedIndex(A,B,w,b); ran=RangeIndex(A,B,w,b,h)
        # Long bursts target one row / column; random phase mixes all types.
        for step in range(220):
            if step<2*b: typ='a'; i=0
            elif step<4*b: typ='b'; i=0
            else: typ=rng.choices(['a','b','w'],[4,4,2])[0]; i=rng.randrange(n)
            k=rng.randrange(d); v=rng.randint(-8,8)
            if typ=='a':
                A[i][k]=v
                for ix in (mix,lag,ran): ix.set_a(i,k,v)
            elif typ=='b':
                B[k][i]=v
                for ix in (mix,lag,ran): ix.set_b(k,i,v)
            else:
                w[k]=v
                for ix in (mix,lag,ran): ix.set_w(k,v)
            counts['updates']+=1
            mix.check_invariants(); counts['invariant_checks']+=1
            # Query the hot intersection, current edited endpoint and random pairs.
            for i,j in [(0,0),(i,rng.randrange(n)),(rng.randrange(n),i),
                        (rng.randrange(n),rng.randrange(n))]:
                z=brute(A,B,w,i,j)
                assert mix.query(i,j)==z and lag.query(i,j)==z
                counts['mixed_and_lagged_queries']+=2
                l,r=sorted((rng.randrange(d+1),rng.randrange(d+1)))
                assert ran.query(i,j,l,r)==brute(A,B,w,i,j,l,r)
                assert ran.query(i,j,0,d)==z
                counts['range_queries']+=2
        counts.update({f'mixed_{k}':v for k,v in mix.stats.items()})
        counts.update({f'lag_{k}':v for k,v in lag.stats.items()})
    # Exhaust every pair and interval in a small signed instance after every edit.
    n,d,b=3,5,2
    A=[[1,-1,0,2,3] for _ in range(n)]; B=[[(-1)**(j+k) for j in range(n)] for k in range(d)]; w=[1,0,-2,3,1]
    ran=RangeIndex(A,B,w,b,5); mix=MixedIndex(A,B,w,b,5); lag=LaggedIndex(A,B,w,b)
    for step in range(60):
        typ=['a','a','b','b','w'][step%5]; k=step%d; i=(step//5)%n; v=(step%7)-3
        if typ=='a': A[i][k]=v
        elif typ=='b': B[k][i]=v
        else: w[k]=v
        for ix in (ran,mix,lag):
            if typ=='a': ix.set_a(i,k,v)
            elif typ=='b': ix.set_b(k,i,v)
            else: ix.set_w(k,v)
        for i in range(n):
            for j in range(n):
                assert mix.query(i,j)==lag.query(i,j)==brute(A,B,w,i,j)
                for l in range(d+1):
                    for r in range(l,d+1):
                        assert ran.query(i,j,l,r)==brute(A,B,w,i,j,l,r)
                        counts['exhaustive_range_queries']+=1
    a,g=F(437,1000),F(63,1000)
    assert a+g==F(1,2)
    t=F(1,18)
    exps={'snapshot_space':2-t*g,'global_update':2-t*(a+g),'query':t*a,
          'dense_global_update':2-t*a,'range_space':2+t*(1-a*(1+g)),
          'range_dense_space':2+t*(1-a),'range_global_update':2-t*a*(1+g)}
    assert exps['dense_global_update']-exps['global_update']==t*g
    assert exps['range_dense_space']-exps['range_space']==t*a*g
    return {'status':'PASS','seed':20261203,'random_trials':72,'counts':dict(sorted(counts.items())),
            'exponents_at_D_N_1_over_18':{k:{'exact':str(v),'decimal':float(v)} for k,v in exps.items()},
            'scope':'Tests exact reference logic using naive static oracle and simulated double-buffer scheduling; not a benchmark or a proof of the imported oracle.'}

if __name__=='__main__':
    print(json.dumps(run(),indent=2))
