import random
from itertools import product
from forkjoin import ForkJoin, Tape, Record, get

def naive(A,l,r,B,a,b,dom=False):
    return sum(w*z for x,w in A[l:r] for y,z in B[a:b] if (x>y if dom else x==y))

def random_range(rng,n):
    x,y=sorted([rng.randrange(n+1),rng.randrange(n+1)])
    return x,y

def test_tape():
    rng=random.Random(333); queries=0
    for s in [1,2,4,9]:
        records=[Record(None,rng.randrange(6),rng.randrange(-4,5)) for _ in range(12)]
        tape=Tape(records,s,3)
        for step in range(22):
            target=rng.randrange(len(records)); e=Record(None,rng.randrange(6),rng.randrange(-4,5))
            tape.insert_before(records[target],e); records.insert(target,e); tape.audit()
            for _ in range(25):
                l,r=random_range(rng,len(records)); a,b=random_range(rng,len(records))
                expected=sum(x.weight*y.weight for x in records[l:r] for y in records[a:b] if x.key==y.key)
                assert tape.join((l,r),(a,b))==expected; queries+=1
    print('Tape: signed joins, every split and Gram/Fenwick audit:',queries,'queries')

def test_history():
    rng=random.Random(821); queries=0; edits=0; splits=0
    for n in [1,3,7,13]:
        init=[(rng.randrange(8),rng.randrange(-3,4)) for _ in range(n)]
        F=ForkJoin(init,block_size=5,light_threshold=4,bits=3); snapshots=[init]
        for phase in range(3):
            for _ in range(8):
                p=rng.randrange(len(snapshots)); i=rng.randrange(n); c=(rng.randrange(8),rng.randrange(-3,4))
                arr=snapshots[p].copy(); arr[i]=c; snapshots.append(arr)
                assert F.assign(p,i,c)==len(snapshots)-1; edits+=1
                for _ in range(12):
                    v,u=(rng.randrange(len(snapshots)) for _ in range(2)); l,r=random_range(rng,n); a,b=random_range(rng,n)
                    for dom in [False,True]:
                        assert F.join(v,l,r,u,a,b,dom)==naive(snapshots[v],l,r,snapshots[u],a,b,dom); queries+=1
            splits+=F.tape.splits; F.tape.audit()
            batch=[]; base=len(snapshots)
            for _ in range(5):
                p=rng.randrange(len(snapshots)); i=rng.randrange(n); c=(rng.randrange(8),rng.randrange(-3,4))
                arr=snapshots[p].copy(); arr[i]=c; snapshots.append(arr); batch.append((p,i,c)); edits+=1
            assert F.batch(batch)==list(range(base,len(snapshots)))
            for _ in range(50):
                v,u=(rng.randrange(len(snapshots)) for _ in range(2)); l,r=random_range(rng,n); a,b=random_range(rng,n)
                for dom in [False,True]:
                    assert F.join(v,l,r,u,a,b,dom)==naive(snapshots[v],l,r,snapshots[u],a,b,dom); queries+=1
        for v,A in enumerate(snapshots):
            assert [get(F.roots[v],0,F.P,i) for i in range(n)]==A
    print('History:',edits,'assignments;',splits,'online splits;',queries,'cross-version equality/dominance queries')

def test_select():
    rng=random.Random(912); checks=0
    for n in [1,4,9]:
        A=[(rng.randrange(4),rng.randrange(4)) for _ in range(n)]
        B=[(rng.randrange(4),rng.randrange(4)) for _ in range(n)]
        F=ForkJoin(A,4,4,2); v=0
        for i,c in enumerate(B): v=F.assign(v,i,c)
        for dom in [False,True]:
            for _ in range(10):
                l,r=random_range(rng,n); a,b=random_range(rng,n)
                pairs=[(i,j) for i in range(l,r) for j in range(a,b) if (A[i][0]>B[j][0] if dom else A[i][0]==B[j][0]) for _ in range(A[i][1]*B[j][1])]
                assert F.join(0,l,r,v,a,b,dom)==len(pairs)
                for k,p in enumerate(pairs,1): assert F.pair_select(0,l,r,v,a,b,k,dom)==p; checks+=1
    print('Weighted pair selection:',checks,'ranks')

def test_exhaustive():
    # Every binary array of length 3 and all pairs of ranges, both predicates.
    checks=0
    for xs in product(range(2),repeat=3):
        A=[(x,1) for x in xs]; F=ForkJoin(A,3,2,1)
        for l in range(4):
            for r in range(l,4):
                for a in range(4):
                    for b in range(a,4):
                        for dom in [False,True]:
                            assert F.join(0,l,r,0,a,b,dom)==naive(A,l,r,A,a,b,dom); checks+=1
    print('Exhaustive binary arrays:',checks,'queries')

if __name__=='__main__':
    test_tape(); test_history(); test_select(); test_exhaustive(); print('ALL CHECKS PASSED')
