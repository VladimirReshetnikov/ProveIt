from itertools import product
from collections import Counter
from random import Random
from reference import History, Gram, ForkDistinct, EpochDistinct, sparse_dot

def truth(values,l,r,k):
    return {x for x,d in Counter(values[l-1:r-1]).items() if d>=k}

def exhaustive():
    cases=edits=0
    for a in product(range(3),repeat=5):
        h=History(a,3,3); atoms=h.atoms(0)
        for l in range(1,7):
            for r in range(l,7):
                for k in range(1,4):
                    d=Counter()
                    for j,p,q,c in atoms:
                        if l<=p<r and q<l:
                            if j==k: d[c]+=1
                            if j==k-1: d[c]-=1
                    assert {c:v for c,v in d.items() if v}=={c:1 for c in truth(a,l,r,k)}
                    cases+=1
        for p in range(1,6):
            for c in range(3):
                v=h.append(0,p,c); d=Counter(atoms)
                for at,w in h.versions[v].delta: d[at]+=w
                assert {x:w for x,w in d.items() if w}==Counter(h.atoms(v))
                assert len(h.versions[v].delta)<=2*(1+2*h.K)*(1+h.K)
                edits+=1
    print(f'exhaustive: {cases:,} threshold identities; {edits:,} local predecessor deltas')

def gram_tests():
    rng=Random(8319); g=Gram(2,deferred=True); ids=[g.new() for _ in range(13)]
    for i in ids:
        for c in range(9):
            if rng.random()<.57: g.add(i,c,rng.choice([-3,-1,1,2]))
    for i in ids: g.add(i,20,1)
    g.add(ids[0],21,-2)
    g.seal(4); g.verify()
    assert g.stats['dense_columns'] and g.stats['rare_columns']
    for step in range(1000):
        i=rng.choice(ids); c=rng.randrange(22)
        d=-g.vec[i].get(c,0) if rng.random()<.65 else rng.choice([-2,-1,1,2])
        g.add(i,c,d); g.verify()
        for _ in range(3):
            a,b=rng.choices(ids,k=2); assert g.dot(a,b)==sparse_dot(g.vec[a],g.vec[b])
    # Force a complete hysteresis cycle independent of the random trace.
    i=g.new()
    for c in range(5): g.add(i,c,1)
    for c in range(4): g.add(i,c,-1)
    g.verify(); assert g.stats['promotions'] and g.stats['demotions']
    print('Gram: 1,000 signed coordinate updates, forced hysteresis; stats',dict(g.stats))

def branching():
    rng=Random(871); N=9; alpha=8; K=3; initial=(0,1,2,3,4,5,6,7,0)
    x=ForkDistinct(initial,alpha,K,2); y=EpochDistinct(initial,alpha,K,2,5)
    snapshots=[initial]; queries=0
    for it in range(24):
        parent=(0 if it%5==0 else len(snapshots)-1 if it%5==1 else rng.randrange(len(snapshots)))
        p=rng.randint(1,N); c=rng.randrange(alpha)
        a=list(snapshots[parent]); a[p-1]=c; snapshots.append(tuple(a))
        v=x.assign(parent,p,c); assert y.assign(parent,p,c)==v
        assert x.h.get(v,p)==y.h.get(v,p)==c
        for q in range(22):
            v1,v2=rng.choices(range(len(snapshots)),k=2)
            l,r=sorted(rng.choices(range(1,N+2),k=2)); s,e=sorted(rng.choices(range(1,N+2),k=2))
            k,j=rng.randint(1,K),rng.randint(1,K); lo,hi=sorted(rng.choices(range(alpha+1),k=2))
            if q%5==0: l,r,s,e,lo,hi=1,N+1,1,N+1,0,alpha; k=j=1
            a=truth(snapshots[v1],l,r,k)&set(range(lo,hi)); b=truth(snapshots[v2],s,e,j)&set(range(lo,hi))
            args=(v1,l,r,k,v2,s,e,j)
            for ds in (x,y):
                assert ds.overlap(*args,lo,hi)==len(a&b)
                if q%7==0:
                    assert ds.union(*args,lo,hi)==len(a|b)
                    assert ds.symmetric_difference(*args,lo,hi)==len(a^b)
                    common=sorted(a&b)
                    for i in range(len(common)+1):
                        assert ds.select_common(*args,i,lo,hi)==(common[i] if i<len(common) else None)
                    A=Counter(snapshots[v1][l-1:r-1]); B=Counter(snapshots[v2][s-1:e-1])
                    assert ds.clipped_multiset(v1,l,r,v2,s,e)==sum(min(K,d,B[c]) for c,d in A.items())
            queries+=1
        if it in (0,7,13,23): x.tape.verify()
        if it==13:
            print('online before bulk rebuild:',dict(x.tape.stats),dict(x.tape.gram.stats))
            x.bulk_rebuild(); x.tape.verify()
    assert x.tape.stats['rebuilds']>0 and x.tape.gram.stats['heavy_queries']>0
    print(f'branching: {len(snapshots)} versions; {queries} randomized query pairs, both engines; final online stats',dict(x.tape.stats),dict(x.tape.gram.stats))

if __name__=='__main__':
    exhaustive(); gram_tests(); branching(); print('ALL CHECKS PASSED')
