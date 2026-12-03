from forkjoin import *
import random, itertools, math
R=random.Random(20261203)
checks=0

def brute(A,B,I,J,kind):
    return [(i,j,h) for i in range(*I) for j in range(*J)
            if (A[i][0]==B[j][0] if kind.startswith('eq') else A[i][0]>B[j][0]) and (not kind.endswith('pos') or i<j)
            for h in range(A[i][1]*B[j][1])]

for backend in (DotOracle,DenseOracle):
    for kind in ('eq','gt','eqpos','gtpos'):
        for trial in range(20):
            n,m,U=R.randrange(1,28),R.randrange(1,28),R.randrange(1,12)
            A=[(R.randrange(U),R.randrange(4)) for _ in range(n)]
            B=[(R.randrange(U),R.randrange(4)) for _ in range(m)]
            F=ForkJoin(A,B,R.randrange(1,10),R.randrange(1,15),U,kind,backend)
            av=[(F.A.initial,A)]; bv=[(F.B.initial,B)]
            for t in range(110):
                pool,tree=R.choice([(av,F.A),(bv,F.B)])
                v,arr=R.choice(pool); i=R.randrange(len(arr))
                new=R.choice([tree.base[i],arr[i],(R.randrange(U),R.randrange(4))])
                child=tree.update(v,i,*new); fresh=arr[:];fresh[i]=new;pool.append((child,fresh))
                if new==arr[i]:assert child is v
                assert list(tree.changes(child,(0,len(arr))))==[(j,tree.base[j],x) for j,x in enumerate(fresh) if x!=tree.base[j]]
                v,a=R.choice(av);w,b=R.choice(bv)
                I=tuple(sorted([R.randrange(n+1),R.randrange(n+1)]));J=tuple(sorted([R.randrange(m+1),R.randrange(m+1)]))
                expected=brute(a,b,I,J,kind)
                assert F.count(v,I,w,J)==len(expected),(kind,I,J)
                if expected:
                    for k in {0,len(expected)-1,R.randrange(len(expected))}:
                        assert F.select(v,I,w,J,k)==expected[k]
                    assert F.sample(v,I,w,J,R) in expected
                checks+=1
# Exhaustive binary inputs, all ranges (static); tests empty cores and unequal lengths.
static_checks=0
for A in itertools.product(range(2),repeat=4):
    for B in itertools.product(range(2),repeat=3):
        a=[(k,1) for k in A];b=[(k,1) for k in B]
        for size in (1,2,3,5):
            F=StaticJoin(a,b,size,3)
            for l in range(5):
                for r in range(l,5):
                    for s in range(4):
                        for t in range(s,4):
                            assert F.count((l,r),(s,t))==len(brute(a,b,(l,r),(s,t),'eq'))
                            static_checks+=1
# Check exponent arithmetic.
eta=.063/.437
amax=.437/(18+.437)
assert 1/.437>2+eta
assert .02<amax
print(f'PASS: {checks:,} branching randomized count/selection/sampling cases')
print(f'PASS: {static_checks:,} exhaustive static range-count cases')
print(f'eta={eta:.12f}; concrete maximum a={amax:.12f}; example a=.02')
print(f'example: preprocessing/space exponent {2-.02*(2+eta):.12f}; dense grid exponent 1.960000000000')
print('Thin-product theorem NOT tested: DotOracle and DenseOracle are exact semantic substitutes.')

# Exercise replays, promotions and disjoint charge certificates on deep trees.
checkpoint_checks=0; promotions=0
for kind in ('eq','gt','eqpos','gtpos'):
    for trial in range(15):
        n=R.randrange(5,20);m=R.randrange(5,20);U=6;h=R.randrange(1,6)
        A=[(R.randrange(U),R.randrange(3)) for _ in range(n)]
        B=[(R.randrange(U),R.randrange(3)) for _ in range(m)]
        F=CheckpointForkJoin(A,B,h,5,U,kind)
        copies=[(A,B)]
        for t in range(250):
            parent=R.randrange(len(copies)) if t%5==0 else len(copies)-1
            a,b=copies[parent];a=a[:];b=b[:];side=R.randrange(2);arr=(a,b)[side]
            i=R.randrange(len(arr));new=(R.randrange(U),R.randrange(3));arr[i]=new
            v=F.update(parent,side,i,*new);assert v==len(copies);copies.append((a,b))
            q=R.randrange(len(copies));a,b=copies[q]
            I=tuple(sorted((R.randrange(n+1),R.randrange(n+1))));J=tuple(sorted((R.randrange(m+1),R.randrange(m+1))))
            assert F.count(q,I,J)==len(brute(a,b,I,J,kind))
            checkpoint_checks+=1
        assert (len(F.marks)-1)*h==len(F.charged)<=len(copies)-1
        promotions+=len(F.marks)-1
print(f'PASS: {checkpoint_checks:,} joint-checkpoint branching queries; {promotions:,} promotions with disjoint charges')
