from reference import *
import random
from fractions import Fraction

R=random.Random(20261203)
checks=defaultdict(int)

def brute(K,states,q):
    a,l,r,b,s,t=q
    return sum(K.direct(x,y) for x in states[a][l:r] for y in states[b][s:t])

def run():
    for U in (1,2,3,7,16):
        for kind in ('eq','lt','abs'):
            K=Kernel(U,kind)
            for x in range(U):
                for y in range(U):
                    a=(x,-3); b=(y,5)
                    assert dot(dict(K.feat(a,0)),dict(K.feat(b,1)))==K.direct(a,b)
                    checks['feature factorization']+=1
    for rep in range(45):
        n=R.randint(1,40); U=R.randint(1,32)
        kind=('eq','lt','abs')[rep%3]; K=Kernel(U,kind)
        def record(): return R.randrange(U),R.randrange(-4,5)
        init=[record() for _ in range(n)]
        S=VRJI(init,K); states=[init]; parents=[0]
        for _ in range(100):
            v=R.randrange(len(states)); p=R.randrange(n); rec=record()
            if R.randrange(5)==0: rec=states[v][p]
            w=S.set(v,p,rec); a=states[v].copy(); a[p]=rec; states.append(a); parents.append(v)
            assert S.materialize(w)==a
            checks['persistent assignments']+=1
        # All persistent roots still correct; equality of canonical roots is iff equality.
        for _ in range(75):
            v,w=[R.randrange(len(states)) for _ in range(2)]
            assert (S.roots[v].id==S.roots[w].id)==(states[v]==states[w])
            l,r=sorted([R.randrange(n+1),R.randrange(n+1)])
            assert list(S.diff(v,w,l,r))==[(p,states[v][p],states[w][p]) for p in range(l,r) if states[v][p]!=states[w][p]]
            checks['canonical interval diffs']+=1
        children=defaultdict(list)
        for v in range(1,len(parents)): children[parents[v]].append(v)
        dfs=[]
        def visit(v):
            dfs.append(v)
            for w in children[v]: visit(w)
        visit(0)
        assert S.ordered(range(len(states)))==dfs
        checks['preorder']+=1
        def query():
            v,w=[R.randrange(len(states)) for _ in range(2)]
            l,r=sorted([R.randrange(n+1),R.randrange(n+1)])
            s,t=sorted([R.randrange(n+1),R.randrange(n+1)])
            return v,l,r,w,s,t
        qs=[query() for _ in range(50)]
        expected=[brute(K,states,q) for q in qs]
        assert [S.single(q) for q in qs]==expected
        checks['individual joins']+=len(qs)
        for threshold in (1,3,15,None):
            vals,L=S.batch(qs,threshold=threshold)
            assert vals==expected
            vs=S.ordered(q[i] for q in qs for i in (0,3))
            assert L==sum(sum(x!=y for x,y in zip(states[v],states[w])) for v,w in zip(vs,vs[1:]))
            assert L<=2*(len(states)-1)
            checks['batch joins']+=len(qs)
        vs=list({q[i] for q in qs for i in (0,3)}); R.shuffle(vs)
        assert S.batch(qs,order=vs)[0]==expected
        checks['alternate-order batch joins']+=len(qs)
        anchors=R.sample(range(len(states)),5)
        f=Frozen(S,anchors,R.randint(1,8))
        for q,e in zip(qs,expected):
            a,b=R.choices(anchors,k=2)
            v,l,r,w,s,t=q
            assert f.anchor_join(a,l,r,b,s,t)==brute(K,states,(a,l,r,b,s,t))
            assert f.near(q,a,b)==e
            checks['frozen anchor joins']+=1
            checks['corrected joins']+=1
        if rep % 3 == 0:
            g=DenseFrozen(S,anchors[:3],max(3,n//4))
            for q,e in zip(qs,expected):
                a,b=R.choices(anchors[:3],k=2)
                assert g.near(q,a,b)==e
                checks['dense-frozen corrected joins']+=1
        # Continue branching after freeze, and repeat a root via a reverting edit.
        a=anchors[0]; p=R.randrange(n); w=S.set(a,p,record()); z=S.set(w,p,states[a][p])
        assert S.roots[z].id==S.roots[a].id
        assert not list(S.diff(z,a))
        assert f.near((z,0,n,a,0,n),a,a)==brute(K,states,(a,0,n,a,0,n))
        checks['post-freeze reversion']+=1
    for _ in range(100):
        X={i:{k:R.randrange(-5,6) for k in R.sample(range(20),R.randrange(21))} for i in range(12)}
        Y={i:{k:R.randrange(-5,6) for k in R.sample(range(20),R.randrange(21))} for i in range(14)}
        W={(R.randrange(12),R.randrange(14)) for _ in range(100)}
        for d in (1,5,12,30):
            assert masked(X,Y,W,d)=={(i,j):dot(X[i],Y[j]) for i,j in W}
            checks['masked multiplication cases']+=1
    a=Fraction(9,4); d=(a-1)/(a+1)
    assert d==Fraction(5,13) and 1+d==a*(1-d)==Fraction(18,13)
    assert Fraction(437,1000)*2+Fraction(63,1000)==Fraction(937,1000)
    assert Fraction(937,2000)-Fraction(437,1000)==Fraction(63,2000)
    checks['exact exponent identities']+=3
    for k,v in checks.items(): print(f'{k}: {v:,}')
    print('PASS: all exact checks; no asymptotic kernel benchmark performed.')

if __name__=='__main__': run()
