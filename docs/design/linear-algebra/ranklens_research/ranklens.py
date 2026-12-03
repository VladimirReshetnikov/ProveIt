"""RankLens semantic reference, exact prime-field arithmetic.
Dense inverse snapshots replace the asymptotically fast persistent backend.
No external dependencies. Indices are zero-based; sparse vectors are dicts.
"""
from dataclasses import dataclass
from random import Random


def zeros(m,n): return [[0]*n for _ in range(m)]
def eye(n): return [[int(i==j) for j in range(n)] for i in range(n)]
def rank(a,p):
    if not a: return 0
    a=[list(x) for x in a]; m=len(a); n=len(a[0]); r=0
    for j in range(n):
        k=next((i for i in range(r,m) if a[i][j]%p),None)
        if k is None: continue
        a[r],a[k]=a[k],a[r]; inv=pow(a[r][j]%p,-1,p)
        for i in range(r+1,m):
            if (f:=a[i][j]*inv%p):
                a[i][j:]=[(x-f*y)%p for x,y in zip(a[i][j:],a[r][j:])]
        r+=1
        if r==m: break
    return r

def inverse(a,p):
    n=len(a); a=[list(x)+e for x,e in zip(a,eye(n))]
    for j in range(n):
        k=next((i for i in range(j,n) if a[i][j]%p),None)
        if k is None: raise ArithmeticError('singular completion')
        a[j],a[k]=a[k],a[j]; f=pow(a[j][j]%p,-1,p)
        a[j]=[x*f%p for x in a[j]]
        for i in range(n):
            if i!=j and (f:=a[i][j]%p):
                a[i]=[(x-f*y)%p for x,y in zip(a[i],a[j])]
    return tuple(tuple(row[n:]) for row in a)

def nonsingular(c, edits, p):
    # det(I+Q^T C P), with each edit (i,j,d)=d e_i e_j^T.
    k=len(edits)
    h=[[(int(a==b)+db*c[ja][ib])%p
        for b,(ib,jb,db) in enumerate(edits)]
       for a,(ia,ja,da) in enumerate(edits)]
    return rank(h,p)==k

def change(c,i,j,d,p):
    d%=p
    if not d: return c
    f=d*pow((1+d*c[j][i])%p,-1,p)%p
    return tuple(tuple((x-f*row[i]*y)%p for x,y in zip(row,c[j])) for row in c)

def detour(c, edits, p):
    edits=[(i,j,d%p) for i,j,d in edits if d%p]
    k=len(edits)
    if not k: return c,0
    if not nonsingular(c,edits,p): raise ArithmeticError('bad endpoint')
    if p<=2*k*k: raise ValueError('field too small for deterministic detour')
    for t in range(2*k*k+1):
        e1=[(i,j,t*d%p) for i,j,d in edits]
        # Test all prefixes relative to original inverse, not to a mutated state.
        if any(not nonsingular(c,e1[:j],p) for j in range(1,k+1)): continue
        if any(not nonsingular(c,edits[:j]+e1[j:],p) for j in range(1,k+1)): continue
        e2=[(i,j,(1-t)*d%p) for i,j,d in edits]
        for i,j,d in e1+e2: c=change(c,i,j,d,p)
        return c,t
    raise AssertionError('detour existence theorem violated')


def sparse_map(size,k,layers,p,rng):
    assert k%layers==0
    width=k//layers
    return tuple({l*width+rng.randrange(width):rng.randrange(p) for l in range(layers)} for _ in range(size))

def linear_combination(maps,vec,p):
    ans={}
    for i,x in vec.items():
        for j,y in maps[i].items(): ans[j]=(ans.get(j,0)+x*y)%p
    return {i:x for i,x in ans.items() if x}

def outer_add(a,x,y,p):
    for i,u in x.items():
        for j,v in y.items(): a[i][j]=(a[i][j]+u*v)%p

@dataclass(frozen=True)
class Version:
    a: tuple
    inv: tuple
    d: int
    parent: int|None
    depth: int
    edit: tuple|None

class RankLens:
    def __init__(self,a,p=1000003,seed=0,cap=None,layers=1,identity=True):
        self.p=p; self.m=len(a); self.n=len(a[0]); rng=Random(seed)
        self.cap=cap if cap is not None else min(self.m,self.n)
        if identity:
            k=max(self.m,self.n)
            self.S=tuple({i:1} for i in range(self.m)); self.T=tuple({i:1} for i in range(self.n))
        else:
            k=2*(2*self.cap+1)*layers
            self.S=sparse_map(self.m,k,layers,p,rng); self.T=sparse_map(self.n,k,layers,p,rng)
        self.k=k
        self.U=[[rng.randrange(p) for _ in range(k)] for _ in range(k)]
        self.V=[[rng.randrange(p) for _ in range(k)] for _ in range(k)]
        self.Wi=[[rng.randrange(p) for _ in range(k)] for _ in range(k)]
        self.Wo=[[rng.randrange(p) for _ in range(k)] for _ in range(k)]
        b=zeros(k,k)
        for i,row in enumerate(a):
            for j,x in enumerate(row):
                if x%p: outer_add(b,{h:x*v%p for h,v in self.S[i].items()},self.T[j],p)
        d=k-rank(b,p)
        self.versions=[Version(tuple(map(tuple,b)),inverse(self.gadget(b,d),p),d,None,0,None)]
        self.detours=0; self.switches=0

    def gadget(self,a,d):
        k=self.k;p=self.p;g=zeros(5*k,5*k)
        for i in range(k):
            for j in range(k):
                g[i][j]=a[i][j];g[i][k+j]=self.U[i][j];g[k+i][j]=self.V[i][j]
                g[k+i][3*k+j]=-self.Wi[i][j]%p;g[4*k+i][k+j]=-self.Wo[i][j]%p
            act=int(i<d); g[k+i][2*k+i]=1-act;g[2*k+i][k+i]=1-act;g[2*k+i][2*k+i]=act
            g[3*k+i][3*k+i]=g[4*k+i][4*k+i]=1
        return g

    def switch_edits(self,d,newd):
        k=self.k
        if d==newd: return []
        j=min(d,newd);sgn=newd-d
        assert abs(sgn)==1
        return [(k+j,2*k+j,-sgn),(2*k+j,k+j,-sgn),(2*k+j,2*k+j,sgn)]

    def add(self,v,i,j,delta):
        old=self.versions[v];c=old.inv;d=old.d;p=self.p;k=self.k
        a=[list(row) for row in old.a]
        for ii,x in self.S[i].items():
            for jj,y in self.T[j].items():
                dd=delta*x*y%p
                if not dd: continue
                a[ii][jj]=(a[ii][jj]+dd)%p
                for dnew in range(max(0,d-1),min(k,d+1)+1):
                    edits=[(ii,jj,dd)]+self.switch_edits(d,dnew)
                    if nonsingular(c,edits,p): break
                else: raise ArithmeticError('no valid completion candidate')
                c,t=detour(c,edits,p); self.detours+=int(t not in (0,1));self.switches+=int(dnew!=d);d=dnew
        self.versions.append(Version(tuple(map(tuple,a)),c,d,v,old.depth+1,(i,j,delta%p)))
        return len(self.versions)-1

    def rank(self,v): return self.k-self.versions[v].d
    def fork(self,v): return v

    def _factors(self,edits):
        p=self.p
        return [{h:delta*x%p for h,x in self.S[i].items() if delta*x%p} for i,j,delta in edits], [self.T[j] for i,j,delta in edits]

    def _blocks(self,v,edits,need_c=True):
        c=self.versions[v].inv;k=self.k;p=self.p;s=len(edits)
        assert s<=k
        P,Q=self._factors(edits)
        X=[[sum(c[4*k+i][a]*x for a,x in P[j].items())%p for j in range(s)] for i in range(s)]
        Y=[[sum(y*c[b][3*k+j] for b,y in Q[i].items())%p for j in range(s)] for i in range(s)]
        C=[[(int(i==j)+sum(y*c[b][a]*x for b,y in Q[i].items() for a,x in P[j].items()))%p for j in range(s)] for i in range(s)] if need_c else None
        return X,Y,C,P,Q

    def rank_after(self,v,edits):
        s=len(edits); p=self.p
        if not s: return self.rank(v)
        if s>self.k: raise ValueError('too many sparse perturbations for reference')
        X,Y,C,_,_=self._blocks(v,edits)
        h=[[0]*s+X[i] for i in range(s)]+[[(-z)%p for z in Y[i]]+C[i] for i in range(s)]
        return self.rank(v)-s+rank(h,p)

    def force(self,v,b,ell):
        """Return ('inconsistent',None), ('ambiguous',None), or ('fixed',value)."""
        k=self.k;p=self.p;c=self.versions[v].inv
        b=linear_combination(self.S,b,p);ell=linear_combination(self.T,ell,p)
        if sum(c[4*k][i]*x for i,x in b.items())%p: return 'inconsistent',None
        if sum(x*c[i][3*k] for i,x in ell.items())%p: return 'ambiguous',None
        return 'fixed',sum(y*c[j][i]*x for j,y in ell.items() for i,x in b.items())%p

    def _delta(self,v,w,budget):
        ed=[];p=self.p
        def step(v,sign):
            node=self.versions[v];i,j,x=node.edit;ed.append((i,j,sign*x%p));return node.parent
        while v!=w:
            if len(ed)>=budget: return None
            dv=self.versions[v].depth;dw=self.versions[w].depth
            if dv>=dw: v=step(v,-1)
            else: w=step(w,1)
        return ed

    def pair(self,v,w,budget=None):
        p=self.p;r=self.rank(v); k=self.k
        ed=self._delta(v,w,min(k,self.cap) if budget is None else min(k,budget))
        if ed is None:
            a=self.versions[v].a;b=self.versions[w].a
            return (rank([[(x-y)%p for x,y in zip(ar,br)] for ar,br in zip(a,b)],p),rank([ar+br for ar,br in zip(a,b)],p),rank(a+b,p))
        s=len(ed)
        if not s: return 0,r,r
        X,Y,_,P,Q=self._blocks(v,ed,False)
        cols={j:t for t,j in enumerate(sorted({j for row in Q for j in row}))}
        rows={i:t for t,i in enumerate(sorted({i for col in P for i in col}))}
        xq=zeros(s,len(cols));py=zeros(len(rows),s)
        for h in range(s):
            for j,y in Q[h].items():
                for i in range(s):xq[i][cols[j]]=(xq[i][cols[j]]+X[i][h]*y)%p
            for i,x in P[h].items():
                for j in range(s):py[rows[i]][j]=(py[rows[i]][j]+x*Y[h][j])%p
        ir={i:t for t,i in enumerate(sorted({i for i,j,x in ed}))};jc={j:t for t,j in enumerate(sorted({j for i,j,x in ed}))}
        dd=zeros(len(ir),len(jc))
        for i,j,x in ed:dd[ir[i]][jc[j]]=(dd[ir[i]][jc[j]]+x)%p
        return rank(dd,p),r+rank(xq,p),r+rank(py,p)
