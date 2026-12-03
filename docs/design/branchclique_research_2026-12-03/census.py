"""Fully persistent induced four-vertex census on top of BranchClique.

The auxiliary updates use O(n log n) persistent array accesses/allocations.
The clique backend uses the slow but resumable reference kernel.
"""
from dataclasses import dataclass
from itertools import combinations, permutations
from math import comb
from branchclique import BranchClique, read, write

EDGES = tuple(combinations(range(4),2))

def mask_of(edges):
    return sum(1 << EDGES.index(tuple(sorted(e))) for e in edges)

PATTERNS = (
    ('empty', ()),
    ('edge', ((0,1),)),
    ('matching', ((0,1),(2,3))),
    ('wedge', ((0,1),(0,2))),
    ('star', ((0,1),(0,2),(0,3))),
    ('path', ((0,1),(1,2),(2,3))),
    ('triangle', ((0,1),(0,2),(1,2))),
    ('cycle', ((0,1),(1,2),(2,3),(0,3))),
    ('paw', ((0,1),(0,2),(1,2),(0,3))),
    ('diamond', ((0,1),(0,2),(0,3),(1,2),(1,3))),
    ('clique', EDGES),
)
NAMES = tuple(name for name,_ in PATTERNS)
CLASSES = {}
for i,(_,edges) in enumerate(PATTERNS):
    for perm in permutations(range(4)):
        mask=mask_of((perm[a],perm[b]) for a,b in edges)
        assert CLASSES.get(mask,i)==i
        CLASSES[mask]=i
assert len(CLASSES)==64
M = [[0]*11 for _ in range(11)]
for j,(_,edges) in enumerate(PATTERNS):
    base=mask_of(edges)
    for s in range(64):
        if s & base == s:
            M[CLASSES[s]][j]+=1
assert all(M[i][i]==1 and all(M[i][j]==0 for j in range(i)) for i in range(11))


def choose(n,k): return comb(n,k) if n>=k>=0 else 0

@dataclass(frozen=True,slots=True)
class Profile:
    deg: object
    tri: object
    common: object
    m: int
    pathsum: int
    diamonds: int
    cycle2: int
    counts: tuple


class Census:
    def __init__(self,n,b,k,initial=None):
        if n<4:
            raise ValueError('census requires n >= 4')
        if initial is not None and any(a not in (0,1) for row in initial for a in row):
            raise ValueError('binary graph required')
        self.n=n
        self.cliques=BranchClique(n,b,k,initial)
        d=t=c=None
        m=pathsum=diamonds=cycle2=0
        if initial is not None and any(a for row in initial for a in row):
            for u in range(n):
                d=self._setvec(d,u,sum(initial[u]))
            for u,v in combinations(range(n),2):
                cv=sum(initial[u][x]*initial[v][x] for x in range(n))
                c=self._setpair(c,u,v,cv)
                e=initial[u][v]; m+=e
                pathsum+=e*(self._vec(d,u)-1)*(self._vec(d,v)-1)
                diamonds+=e*choose(cv,2); cycle2+=choose(cv,2)
            for u in range(n):
                twice=sum(initial[u][v]*self._pair(c,u,v) for v in range(n) if v!=u)
                assert twice%2==0
                t=self._setvec(t,u,twice//2)
        self.versions=[self._finish(0,d,t,c,m,pathsum,diamonds,cycle2)]

    def _vec(self,root,u): return read(root,0,self.n,u)
    def _setvec(self,root,u,v): return write(root,0,self.n,u,v)
    def _pair(self,root,u,v):
        assert u!=v
        u,v=sorted((u,v))
        return read(root,0,self.n**2,u*self.n+v)
    def _setpair(self,root,u,v,w):
        assert u!=v
        u,v=sorted((u,v))
        return write(root,0,self.n**2,u*self.n+v,w)

    def _finish(self,ver,d,t,c,m,pathsum,diamonds,cycle2):
        n=self.n
        wedge=star=paw=triangle3=0
        for u in range(n):
            du,tu=self._vec(d,u),self._vec(t,u)
            wedge+=choose(du,2); star+=choose(du,3)
            paw+=tu*(du-2); triangle3+=tu
        assert triangle3%3==0 and cycle2%2==0
        triangle=triangle3//3
        counts=(choose(n,4),m*choose(n-2,2),choose(m,2)-wedge,
                (n-3)*wedge,star,pathsum-3*triangle,(n-3)*triangle,
                cycle2//2,paw,diamonds,self.cliques.count(ver))
        assert all(x>=0 for x in counts)
        return Profile(d,t,c,m,pathsum,diamonds,cycle2,counts)

    def toggle(self,ver,u,v):
        u,v=self.cliques._validate_pair(u,v)
        old=self.versions[ver]
        A=lambda i,j:self.cliques.weight(ver,i,j)
        delta=1-2*A(u,v)
        d=old.deg; t=old.tri; c=old.common
        for i in (u,v):
            d=self._setvec(d,i,self._vec(d,i)+delta)
        common=[]
        for x in range(self.n):
            if x in (u,v): continue
            ax,bx=A(u,x),A(v,x)
            if ax*bx: common.append(x)
            if bx: c=self._setpair(c,u,x,self._pair(c,u,x)+delta*bx)
            if ax: c=self._setpair(c,v,x,self._pair(c,v,x)+delta*ax)
        for i in (u,v):
            t=self._setvec(t,i,self._vec(t,i)+delta*len(common))
        for x in common:
            t=self._setvec(t,x,self._vec(t,x)+delta)
        new=self.cliques.toggle(ver,u,v)
        Anew=lambda i,j:self.cliques.weight(new,i,j)
        ps,di,cy=old.pathsum,old.diamonds,old.cycle2
        pairs=[(u,v)] + [(i,x) for i in (u,v) for x in range(self.n) if x not in (u,v)]
        for i,j in pairs:
            co,cn=self._pair(old.common,i,j),self._pair(c,i,j)
            eo,en=A(i,j),Anew(i,j)
            ps+=en*(self._vec(d,i)-1)*(self._vec(d,j)-1)-eo*(self._vec(old.deg,i)-1)*(self._vec(old.deg,j)-1)
            di+=en*choose(cn,2)-eo*choose(co,2)
            cy+=choose(cn,2)-choose(co,2)
        assert new==len(self.versions)
        self.versions.append(self._finish(new,d,t,c,old.m+delta,ps,di,cy))
        return new

    def noninduced(self,ver): return dict(zip(NAMES,self.versions[ver].counts))

    def induced(self,ver):
        N=self.versions[ver].counts
        I=[0]*11
        for i in range(10,-1,-1):
            I[i]=N[i]-sum(M[i][j]*I[j] for j in range(i+1,11))
        assert all(x>=0 for x in I) and sum(I)==choose(self.n,4)
        return dict(zip(NAMES,I))
