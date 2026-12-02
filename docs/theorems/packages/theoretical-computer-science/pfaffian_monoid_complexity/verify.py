#!/usr/bin/env python3
"""Exact small-instance checks for the Pfaffian/monoid compiler.
Only standard library. The Boolean grid is exponential, not imported PIT.
"""
from functools import lru_cache
from itertools import product
from random import Random


def pf_int(A):
    @lru_cache(None)
    def rec(I):
        if not I: return 1
        if len(I) % 2: return 0
        return sum((-1)**(j+1)*A[I[0]][I[j]]*rec(I[1:j]+I[j+1:])
                   for j in range(1,len(I)) if A[I[0]][I[j]])
    return rec(tuple(range(len(A))))


def principal(A,I):
    return [[A[i][j] for j in I] for i in I]


def skew(k,rng):
    A=[[0]*k for _ in range(k)]
    for i in range(k):
        for j in range(i+1,k):
            A[i][j]=rng.choice([-2,-1,0,0,1,2]); A[j][i]=-A[i][j]
    return A


def compiler(blocks,labels,identity=0,fixed=None):
    """blocks = ([(var,sign),...], #anchors, integer skew matrix).
    Edge records: (mask, monoid basis index, integer coefficient), i<j.
    Dummy and gadget edges use weight +1 in global upper orientation.
    """
    n=len(labels); fixed=fixed or {}; ports=[[] for _ in labels]; edges={}; N=0; dummy=[]
    def edge(i,j,coef=1,mask=0,state=identity):
        assert i!=j
        if i>j: i,j=j,i
        assert (i,j) not in edges
        if coef: edges[i,j]=(mask,state,coef)
    for inc,anchors,A in blocks:
        k=len(inc)+anchors; assert len(A)==k
        for j,(var,sign) in enumerate(inc): ports[var].append((N+j,sign))
        for i in range(k):
            for j in range(i+1,k): edge(N+i,N+j,A[i][j])
        N+=k
    for i,ps in enumerate(ports):
        assert 1<=len(ps)<=2
        if len(ps)==1:
            ps.append((N,ps[0][1])); dummy.append(N); N+=1
    for i,((u,s),(v,t)) in enumerate(ports):
        def marker(a,b,bit):
            if i not in fixed or fixed[i]==bit:
                edge(a,b,mask=(1<<i) if bit else 0,state=labels[i][bit])
        a=N; N+=1
        if s==t:
            c=N; N+=1
            marker(a,c,1^s)     # both internal
            marker(u,a,s)       # both external
            edge(c,v)
        else:
            marker(u,a,s)       # u external, v internal
            marker(a,v,1^s)     # u internal, v external
    if N%2: dummy.append(N); N+=1
    for j,u in enumerate(dummy):
        for v in dummy[j+1:]: edge(u,v)
    return N,edges


def pf_symbolic(N,edges,mul,identity=0):
    """Independent exact matching expansion; monomials keyed by bit masks."""
    @lru_cache(None)
    def rec(I):
        if not I: return {(0,identity):1}
        out={}; u=I[0]
        for j in range(1,len(I)):
            e=edges.get((u,I[j]))
            if e is None: continue
            mask,g,c=e; c*=(-1)**(j+1)
            for (mask2,h),d in rec(I[1:j]+I[j+1:]).items():
                assert not mask&mask2 # markers of a single variable never coexist in full matchings
                key=(mask|mask2,mul[g][h]); out[key]=out.get(key,0)+c*d
        return {k:v for k,v in out.items() if v}
    return rec(tuple(range(N)))


def brute(blocks,labels,mul,identity=0,fixed=None):
    n=len(labels); out={}; fixed=fixed or {}
    for bits in product((0,1),repeat=n):
        if any(bits[i]!=b for i,b in fixed.items()): continue
        c=1
        for inc,k,A in blocks:
            I=[j for j,(i,s) in enumerate(inc) if bits[i]^s]+list(range(len(inc),len(inc)+k))
            c*=pf_int(principal(A,I))
        if c:
            g=identity
            for i,b in enumerate(bits): g=mul[g][labels[i][b]]
            out[sum(b<<i for i,b in enumerate(bits)),g]=abs(c)
    return out


class Ring:
    def __init__(self,table,identity=0):
        self.table=table; self.q=len(table); self.zero=(0,)*self.q; self.one=self.atom(identity,1)
    def atom(self,g,c): return tuple(c if j==g else 0 for j in range(self.q))
    def add(self,a,b): return tuple(x+y for x,y in zip(a,b))
    def scale(self,a,c): return tuple(c*x for x in a)
    def mul(self,a,b):
        ans=[0]*self.q
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):
                    if y: ans[self.table[i][j]]+=x*y
        return tuple(ans)
    def div(self,a,k):
        assert all(x%k==0 for x in a)
        return tuple(x//k for x in a)


def evaluate_matrix(N,edges,point,R):
    A=[[R.zero for _ in range(N)] for _ in range(N)]
    for (i,j),(mask,g,c) in edges.items():
        if mask: c*=point[mask.bit_length()-1]
        A[i][j]=R.atom(g,c); A[j][i]=R.atom(g,-c)
    return A


def pf_newton(M,R):
    N=len(M); r=N//2; assert not N%2
    if r==0: return R.one
    C=[list(M[i+1] if i%2==0 else M[i-1]) for i in range(N)]
    for i in range(0,N,2): C[i]=[R.scale(a,-1) for a in C[i]]
    def mm(A,B):
        D=[[R.zero for j in range(N)] for i in range(N)]
        for i in range(N):
            for k in range(N):
                if A[i][k]!=R.zero:
                    for j in range(N):
                        if B[k][j]!=R.zero: D[i][j]=R.add(D[i][j],R.mul(A[i][k],B[k][j]))
        return D
    power=C; traces=[R.zero]; d=[R.one]; p=[R.one]
    for k in range(1,r+1):
        tr=R.zero
        for i in range(N): tr=R.add(tr,power[i][i])
        traces.append(tr)
        val=R.zero
        for i in range(1,k+1): val=R.add(val,R.scale(R.mul(d[k-i],traces[i]),(-1)**(i-1)))
        d.append(R.div(val,k))
        val=d[k]
        for i in range(1,k): val=R.add(val,R.scale(R.mul(p[i],p[k-i]),-1))
        p.append(R.div(val,2))
        if k<r: power=mm(power,C)
    return p[-1]


def eval_poly(P,point,R):
    out=[0]*R.q
    for (mask,g),v in P.items():
        for i,x in enumerate(point):
            if mask>>i&1: v*=x
        out[g]+=v
    return tuple(out)


def support_by_points(blocks,labels,R,points,fixed=None):
    N,E=compiler(blocks,labels,fixed=fixed)
    found=set()
    for point in points:
        vals=pf_newton(evaluate_matrix(N,E,point,R),R)
        found.update(g for g,val in enumerate(vals) if val)
    return found


def enumerate_with_points(blocks,labels,R,points,target):
    """Prefix pruning as in proof, grid only for these small checks."""
    def visit(fixed):
        if not support_by_points(blocks,labels,R,points,fixed)&target: return
        if len(fixed)==len(labels):
            yield sum(v<<i for i,v in fixed.items()); return
        i=len(fixed)
        for b in (0,1): yield from visit({**fixed,i:b})
    return list(visit({}))


def make_random(rng,n,m):
    inc=[[] for _ in range(m)]
    for i in range(n):
        for v in rng.sample(range(m),rng.choice([1,2]) if m>=2 else 1):
            inc[v].append((i,rng.randrange(2)))
    blocks=[]
    for I in inc:
        k=rng.randrange(3); blocks.append((I,k,skew(len(I)+k,rng)))
    return blocks


def main():
    rng=Random(20261202)
    # Cyclic, saturated addition, and two Boolean flags (union).
    tables=[[[ (i+j)%3 for j in range(3)] for i in range(3)],
            [[min(i+j,3) for j in range(4)] for i in range(4)],
            [[i|j for j in range(4)] for i in range(4)]]
    coeff_checks=0; nonzero=0; eval_checks=0
    for k in range(160):
        n=rng.randint(1,5); blocks=make_random(rng,n,rng.randint(1,4))
        R=Ring(tables[k%3]); labels=[(rng.randrange(R.q),rng.randrange(R.q)) for _ in range(n)]
        fixed={i:rng.randrange(2) for i in range(n) if rng.random()<0.27}
        N,E=compiler(blocks,labels,fixed=fixed); P=pf_symbolic(N,E,R.table)
        expected=brute(blocks,labels,R.table,fixed=fixed)
        assert {key:abs(c) for key,c in P.items()}==expected,(k,blocks,labels,fixed,P,expected)
        coeff_checks+=1; nonzero+=len(expected)
        if k<80:
            point=tuple(rng.randint(-3,3) for i in range(n))
            assert pf_newton(evaluate_matrix(N,E,point,R),R)==eval_poly(P,point,R)
            eval_checks+=1
    print(f'PASS: {coeff_checks} randomized support/coefficient checks, {nonzero} nonzero assignment coefficients')
    print(f'PASS: {eval_checks} exact Newton/Pfaffian ring evaluations (cyclic, saturation, OR monoids)')
    # Local cancellation: all four vertices have perfect matchings but the
    # Pfaffian is 1*1-1*1=0; this is not mere graph support.
    A=[[0]*4 for _ in range(4)]
    for i,j in [(0,1),(2,3),(0,2),(1,3)]: A[i][j]=1; A[j][i]=-1
    assert pf_int(A)==0
    blocks=[([(i,0) for i in range(4)],0,A)]
    labels=[(0,1)]*4; R=Ring(tables[1]); N,E=compiler(blocks,labels)
    assert not any(mask==15 for mask,g in pf_symbolic(N,E,R.table))
    print('PASS: genuine local Pfaffian cancellation retained')
    # Two vertices with three parallel edges, both local constraints exactly one.
    A=[[0]*4 for _ in range(4)]
    for i in range(3): A[i][3]=1; A[3][i]=-1
    blocks=[([(i,0) for i in range(3)],1,A)]*2
    R=Ring(tables[1]); labels=[(0,1),(0,2),(0,2)]
    points=list(product((0,1),repeat=3)); got=support_by_points(blocks,labels,R,points)
    assert got=={1,2}
    assert set(enumerate_with_points(blocks,labels,R,points,{2}))=={2,4}
    print('PASS: attainable weights {1,2}; both exact-weight-2 witnesses enumerated once')
    # 6-state automaton; check all bit strings of length at most 9.
    tau0=(1,2,0,5,5,5); tau1=(3,5,5,4,0,5)
    def comp(f,g): return tuple(g[x] for x in f)
    assert comp(tau0,tau1)!=comp(tau1,tau0)
    monoid={tuple(range(6))}; todo=list(monoid)
    while todo:
        f=todo.pop()
        for t in (tau0,tau1):
            h=comp(f,t)
            if h not in monoid: monoid.add(h); todo.append(h)
    for n in range(10):
        for b in product((0,1),repeat=n):
            s=0
            for x in b: s=(tau0,tau1)[x][s]
            assert (s==0)==(n%3==0 and all(len(set(b[i:i+3]))==1 for i in range(0,n,3)))
    print(f'PASS: noncommutative transition monoid has {len(monoid)} elements; automaton exhaustive through length 9')
    print('All finite checks passed. These are not tests of the imported hitting-set theorem or its asymptotic runtime.')

if __name__=='__main__': main()
