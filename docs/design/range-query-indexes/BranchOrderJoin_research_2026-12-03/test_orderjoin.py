import random
from itertools import product
from orderjoin import BranchOrderJoin, signed_dominance, rect, schoolbook, strassen_panel


def gt(a,l,r,s,t):
    return sum(a[i]>a[j] for i in range(l,r) for j in range(s,t))


def inv(a,l,r):
    return sum(a[i]>a[j] for i in range(l,r) for j in range(i+1,r))


def check(v,a,rng,all_ranges=False):
    n=len(a)
    assert [v.get(i) for i in range(n)]==a
    intervals=[(i,j) for i in range(n+1) for j in range(i,n+1)]
    samples=intervals if all_ranges else rng.choices(intervals,k=18)
    for l,r in samples:
        assert v.inversions(l,r)==inv(a,l,r),(a,l,r)
    pairs=product(intervals,repeat=2) if all_ranges else zip(samples,rng.choices(intervals,k=len(samples)))
    for (l,r),(s,t) in pairs:
        g=gt(a,l,r,s,t); h=gt(a,s,t,l,r)
        assert v.compare(l,r,s,t)==(g,(r-l)*(t-s)-g-h,h),(a,l,r,s,t)
    for i,j in product(range(v.m),repeat=2):
        l,r=v._bounds(i); s,t=v._bounds(j)
        assert rect(v.q,0,v.m,i,i+1,j,j+1,v.m)==gt(a,l,r,s,t)


def test_signed(rng):
    count=0
    for _ in range(350):
        nr,nc=rng.randrange(1,8),rng.randrange(1,8)
        X=[(rng.randrange(-3,4),rng.randrange(nr),rng.randrange(-3,4)) for _ in range(rng.randrange(0,30))]
        Y=[(rng.randrange(-3,4),rng.randrange(nc),rng.randrange(-3,4)) for _ in range(rng.randrange(0,30))]
        want=[[0]*nc for _ in range(nr)]
        for x,i,w in X:
            for y,j,v in Y:
                if x>y: want[i][j]+=w*v
        for side,t in product([0,1],[1,2,5,50]):
            st=[]
            assert signed_dominance(X,Y,nr,nc,t,side,stats=st)==want
            assert st[0]['local_candidate_pairs'] <= t*st[0]['other_atoms']
            count+=1
    return count


def main():
    rng=random.Random(20261203)
    cases=test_signed(rng)
    print('Signed rectangular bucket oracle cases:',cases)
    for _ in range(250):
        r,k,c=(rng.randint(1,19) for _ in range(3))
        A=[[rng.randint(-7,7) for _ in range(k)] for _ in range(r)]
        B=[[rng.randint(-7,7) for _ in range(c)] for _ in range(k)]
        assert strassen_panel(A,B,cutoff=2)==schoolbook(A,B)
    print('Exact signed rectangular Strassen-panel cases:',250)
    exhaustive=0
    for n in range(1,5):
        for vals in product([-1,0,1],repeat=n):
            a=list(vals)
            for b in range(1,n+2):
                v=BranchOrderJoin.build(a,b,domain=(-4,4),t=2)
                check(v,a,rng,True); exhaustive+=1
    print('Exhaustive static array/block-size cases:',exhaustive)
    histories=updates=checks=0
    for n in [1,2,3,5,8,13,17,25,36,63]:
        for _ in range(5):
            b=rng.randint(1,n+1)
            a=[rng.randrange(-5,6) for _ in range(n)]
            v=BranchOrderJoin.build(a,b,domain=(-8,8),t=rng.randint(1,8))
            vs=[(v,a)]; histories+=1
            for j in range(28):
                root,old=rng.choice(vs); new=old[:]
                edits=[(rng.randrange(n),rng.randrange(-5,6)) for _ in range(rng.randrange(0,2*n+1))]
                for i,x in edits: new[i]=x
                st=[]
                vb=root.batch_set(edits,t=rng.randint(1,10),stats=st)
                vp=root.batch_set(edits,method='point')
                check(vb,new,rng); check(vp,new,rng)
                if new==old: assert vb is root and vp is root
                for stats in st:
                    assert stats['local_candidate_pairs']<=stats['bucket_cap']*stats['other_atoms']
                vs.append((vb,new)); updates+=1; checks+=2
                historical,ha=rng.choice(vs)
                check(historical,ha,rng); checks+=1
    print('Branching histories:',histories)
    print('Bulk transactions checked against both engines:',updates)
    print('Version checks (including historical replay):',checks)
    # Exercise the unconditional fast oracle through the actual index.
    a=[rng.randrange(-4,5) for _ in range(49)]
    mm=lambda A,B:strassen_panel(A,B,cutoff=2)
    v=BranchOrderJoin.build(a,b=7,domain=(-8,8),t=3,mm=mm)
    for j in range(24):
        z=a[:]; edits=[(rng.randrange(len(a)),rng.randrange(-4,5)) for _ in range(20)]
        for i,x in edits: z[i]=x
        u=v.batch_set(edits,t=3,mm=mm)
        check(u,z,rng); check(v,a,rng)
    print('Strassen-backed transactions with old-root replay:',24)
    try:
        v.batch_set([(0,1),(100,0)])
    except ValueError:
        check(v,a,rng)
    else:
        raise AssertionError('invalid transaction accepted')
    print('Invalid transaction rejected, parent unchanged.')
    print('All differential and invariant tests passed.')

if __name__=='__main__': main()
