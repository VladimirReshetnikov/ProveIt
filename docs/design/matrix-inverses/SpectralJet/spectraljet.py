"""SpectralJet reference implementation.

Exact coefficients in F_p[z,t]/(z^(K+1),t^(C+1)); p must be prime.
Schoolbook multiplication and elimination are intentional: this demonstrates the
persistent representation, not the assumed asymptotically fast kernels.
All public indices are zero-based. Versions are integer handles.
"""
from dataclasses import dataclass
from typing import Optional


class Ring:
    def __init__(self, p, K, C=0):
        if p < 2 or K < 1 or C < 0:
            raise ValueError('require a prime p, K>=1, C>=0')
        self.p, self.K, self.C = p, K, C
        self.W = C + 1
        self.N = (K+1)*self.W
        self.zero = (0,)*self.N
        self.one = (1,)+(0,)*(self.N-1)

    def const(self, x):
        return (x % self.p,)+(0,)*(self.N-1)

    def add(self, a, b):
        return tuple((x+y) % self.p for x,y in zip(a,b))

    def sub(self, a, b):
        return tuple((x-y) % self.p for x,y in zip(a,b))

    def neg(self, a):
        return tuple(-x % self.p for x in a)

    def mul(self, a, b):
        if a == self.zero or b == self.zero:
            return self.zero
        if a == self.one:
            return b
        if b == self.one:
            return a
        w, K, C, p = self.W, self.K, self.C, self.p
        out = [0]*self.N
        aa = [(i//w, i%w, x) for i,x in enumerate(a) if x]
        bb = [(i//w, i%w, x) for i,x in enumerate(b) if x]
        for i,j,x in aa:
            for k,l,y in bb:
                if i+k <= K and j+l <= C:
                    out[(i+k)*w+j+l] += x*y
        return tuple(x%p for x in out)

    def dot(self, a, b):
        v = self.zero
        for x,y in zip(a,b):
            v = self.add(v, self.mul(x,y))
        return v

    def inv_unit(self, a):
        """Only units congruent to 1 modulo z are needed. No field division."""
        if a[:self.W] != self.one[:self.W]:
            raise ValueError('unit must be 1 mod z')
        # Newton iteration doubles z-adic precision, valid also in char. 2.
        x = self.one
        precision = 1
        two = self.const(2)
        while precision <= self.K:
            x = self.mul(x, self.sub(two, self.mul(a, x)))
            precision *= 2
        assert self.mul(a,x) == self.one
        return x

    def ztimes(self, c):
        """Embed z*c(t) where c is a scalar or a sequence of cost coeffs."""
        if isinstance(c, int):
            c = [c]
        if len(c) > self.W:
            raise ValueError('cost degree exceeds truncation')
        out = [0]*self.N
        for i,x in enumerate(c):
            out[self.W+i] = x%self.p
        return tuple(out)

    def euler_z(self, a):
        return tuple((i//self.W)*x % self.p for i,x in enumerate(a))

    def trace_series(self, determinant, n):
        return self.sub(self.const(n), self.mul(self.euler_z(determinant),
                                               self.inv_unit(determinant)))

    def coeff(self, a, length, cost=0):
        if not 0 <= length <= self.K or not 0 <= cost <= self.C:
            raise IndexError('coefficient outside truncation')
        return a[length*self.W+cost]

    def mm(self, a,b):
        if not a:
            return []
        if not b:
            raise ValueError('empty inner dimension; handle separately')
        bt = list(zip(*b))
        return [[self.dot(row,col) for col in bt] for row in a]

    def inv_det(self, a):
        """Classical elimination on a matrix congruent to I mod z."""
        n = len(a)
        m = [list(row)+[self.one if i==j else self.zero for j in range(n)]
             for i,row in enumerate(a)]
        det = self.one
        for i in range(n):
            pivot = m[i][i]
            inv = self.inv_unit(pivot)
            det = self.mul(det,pivot)
            m[i] = [self.mul(x,inv) for x in m[i]]
            for j in range(n):
                if j != i and m[j][i] != self.zero:
                    f=m[j][i]
                    m[j]=[self.sub(x,self.mul(f,y)) for x,y in zip(m[j],m[i])]
        return [r[n:] for r in m],det


def freeze(m):
    return tuple(tuple(r) for r in m)


@dataclass(frozen=True, slots=True)
class Desc:
    base: int
    prev: Optional['Desc']
    edit: tuple
    lower: tuple
    upper: tuple
    pivot: tuple
    pinv: tuple
    length: int


@dataclass(frozen=True, slots=True)
class Micro:
    prev: Optional[int]
    anchor: int
    left: tuple
    right: tuple


@dataclass(slots=True)
class Version:
    parent: Optional[int]
    depth: int
    edit: Optional[tuple]
    macro_base: int = 0
    primary: Optional[Desc] = None
    secondary: Optional[Desc] = None
    micro: Optional[Micro] = None
    major: Optional[tuple] = None
    det: Optional[tuple] = None
    traces: Optional[tuple] = None
    zeta: Optional[tuple] = None


class SpectralJet:
    def __init__(self, A, p, K, C=0, b=2, B=4, matrix_is_series=False):
        if not 1 <= b <= B or B % b:
            raise ValueError('require b|B, 1<=b<=B')
        if not A or any(len(row)!=len(A) for row in A):
            raise ValueError('require square A')
        self.n = len(A)
        self.r = R = Ring(p,K,C)
        self.b,self.B=b,B
        if matrix_is_series:
            M = [[tuple(a) for a in row] for row in A]
            for i,row in enumerate(M):
                for j,a in enumerate(row):
                    if len(a)!=R.N or a[:R.W]!=(R.one if i==j else R.zero)[:R.W]:
                        raise ValueError('M must be congruent to I modulo z')
        else:
            M = [[R.sub(R.one if i==j else R.zero,R.ztimes(A[i][j]))
                  for j in range(self.n)] for i in range(self.n)]
        inv,det=R.inv_det(M)
        self.v=[Version(None,0,None,major=freeze(inv),
                        micro=Micro(None,0,(),()),det=det,
                        traces=R.trace_series(det,self.n),zeta=R.inv_unit(det))]
        self.desc_builds=self.micro_builds=self.major_builds=0

    def _ancestor(self, v, steps):
        for _ in range(steps):
            v=self.v[v].parent
            assert v is not None
        return v

    def _path(self, a, v):
        edits=[]
        while v!=a:
            edits.append(self.v[v].edit)
            v=self.v[v].parent
        return edits[::-1]

    def _blocks(self, a, m):
        blocks=[]
        while m!=a:
            block=self.v[m].micro
            assert block is not None
            blocks.append(block)
            m=block.prev
        return blocks[::-1]

    def _micro_entry(self,m,i,j):
        R=self.r
        a=self.v[m].micro.anchor
        s=self.v[a].major[i][j]
        for block in self._blocks(a,m):
            s=R.add(s,R.dot(block.left[i], [row[j] for row in block.right]))
        return s

    def _concat(self,blocks):
        L=[[] for _ in range(self.n)]
        Rt=[]
        for block in blocks:
            for i,row in enumerate(block.left):
                L[i].extend(row)
            Rt.extend(block.right)
        return L,Rt

    def _selected(self,m,I,J):
        """C_m[:,I], C_m[J,:], with duplicates retained."""
        R=self.r
        a=self.v[m].micro.anchor
        S=self.v[a].major
        cols=[[row[i] for i in I] for row in S]
        rows=[list(S[j]) for j in J]
        blocks=self._blocks(a,m)
        if blocks:
            L,V=self._concat(blocks)
            dc=R.mm(L, [[row[i] for i in I] for row in V])
            dr=R.mm([L[j] for j in J],V)
            cols=[[R.add(x,y) for x,y in zip(a,b)] for a,b in zip(cols,dc)]
            rows=[[R.add(x,y) for x,y in zip(a,b)] for a,b in zip(rows,dr)]
        return cols,rows

    def _build_micro(self,m):
        if self.v[m].micro is not None:
            return
        R=self.r
        prev=self._ancestor(m,self.b)
        edits=self._path(prev,m)
        I=[i for i,j,d in edits]; J=[j for i,j,d in edits]
        delta=[d for i,j,d in edits]
        X,Y=self._selected(prev,I,J)
        P=[[R.mul(x,d) for x,d in zip(row,delta)] for row in X]
        H=[[R.add(R.one if s==t else R.zero,P[J[s]][t])
            for t in range(self.b)] for s in range(self.b)]
        inv,_=R.inv_det(H)
        L=[[R.neg(x) for x in row] for row in R.mm(P,inv)]
        a=self.v[m].macro_base
        assert self.v[a].major is not None and self.v[a].micro is not None
        self.v[m].micro=Micro(prev,a,freeze(L),freeze(Y))
        self.micro_builds+=1

    def _build_major(self,a):
        if self.v[a].major is not None:
            return
        R=self.r
        prev=self._ancestor(a,self.B)
        blocks=self._blocks(prev,a)
        L,V=self._concat(blocks)
        D=R.mm(L,V)
        S=self.v[prev].major
        self.v[a].major=freeze([[R.add(x,y) for x,y in zip(row,d)]
                               for row,d in zip(S,D)])
        self.major_builds+=1

    @staticmethod
    def _records(desc):
        out=[]
        while desc is not None:
            out.append(desc)
            desc=desc.prev
        return out[::-1]

    def _append(self,m,prev,edit):
        R=self.r
        i,j,d=edit
        old=self._records(prev)
        k=len(old)
        c=[R.mul(d,self._micro_entry(m,e.edit[1],i)) for e in old]
        row=[R.mul(e.edit[2],self._micro_entry(m,j,e.edit[0])) for e in old]
        h=R.add(R.one,R.mul(d,self._micro_entry(m,j,i)))
        x=[]; y=[]
        for t,e in enumerate(old):
            x.append(R.sub(c[t],R.dot(e.lower,x)))
            y.append(R.sub(row[t],R.dot(y,e.upper)))
        u=tuple(R.mul(e.pinv,x[t]) for t,e in enumerate(old))
        l=tuple(R.mul(y[t],e.pinv) for t,e in enumerate(old))
        pivot=R.sub(h,R.dot(l,x))
        inv=R.inv_unit(pivot)
        self.desc_builds+=1
        return Desc(m,prev,edit,l,u,pivot,inv,k+1)

    def _rebased(self,m,v):
        """Only called at depth m.depth+b. Memoize auxiliary prefixes."""
        todo=[]; w=v; desc=None
        while w!=m:
            node=self.v[w]
            for candidate in (node.primary,node.secondary):
                if candidate is not None and candidate.base==m:
                    desc=candidate
                    break
            if desc is not None:
                break
            todo.append(w)
            w=node.parent
        for w in reversed(todo):
            node=self.v[w]
            desc=self._append(m,desc,node.edit)
            if w==v:
                node.primary=desc
            else:
                assert node.secondary is None
                node.secondary=desc
        return desc

    def add(self,parent,i,j,delta):
        """A_child[i,j](t) = A_parent[i,j](t)+delta(t)."""
        return self.add_raw(parent,i,j,self.r.neg(self.r.ztimes(delta)))

    def add_raw(self,parent,i,j,delta):
        """M_child = M_parent + delta * e_i e_j^T, delta in (z).
        For general M, .entry/.det are valid; .traces is n-z*d(log det)/dz,
        not necessarily trace(M^-1). .add/.assign use the linear M convention.
        """
        if not 0<=parent<len(self.v) or not 0<=i<self.n or not 0<=j<self.n:
            raise IndexError('invalid handle or matrix index')
        R=self.r; b,B=self.b,self.B
        delta=tuple(x%R.p for x in delta)
        if len(delta)!=R.N or any(delta[:R.W]):
            raise ValueError('delta must belong to ideal (z)')
        p=self.v[parent]; d=p.depth+1
        edit=(i,j,delta)
        v=len(self.v); node=Version(parent,d,edit,macro_base=p.macro_base)
        self.v.append(node)
        if d>=2*b and d%b==0:
            m=self._ancestor(v,b)
            self._build_micro(m)
            desc=self._rebased(m,v)
        else:
            m=p.primary.base if p.primary is not None else 0
            desc=self._append(m,p.primary,edit)
            node.primary=desc
        if d>=2*B and d%B==0:
            a=self._ancestor(v,B)
            self._build_major(a)
            node.macro_base=a
        node.det=R.mul(p.det,desc.pivot)
        node.traces=R.trace_series(node.det,self.n)
        node.zeta=R.inv_unit(node.det)
        return v

    def entry(self,v,i,j):
        """Entire truncated walk series of (I-zA(t))^(-1)[i,j]."""
        R=self.r; desc=self.v[v].primary
        if desc is None:
            return self.v[0].major[i][j]
        m=desc.base
        old=self._records(desc)
        a=[R.mul(e.edit[2],self._micro_entry(m,i,e.edit[0])) for e in old]
        rhs=[self._micro_entry(m,e.edit[1],j) for e in old]
        y=[]
        for t,e in enumerate(old):
            y.append(R.sub(rhs[t],R.dot(e.lower,y)))
        x=[R.mul(e.pinv,y[t]) for t,e in enumerate(old)]
        for t in range(len(old)-1,-1,-1):
            for h,u in enumerate(old[t].upper):
                x[h]=R.sub(x[h],R.mul(u,x[t]))
        return R.sub(self._micro_entry(m,i,j),R.dot(a,x))

    def assign(self,v,i,j,value):
        R=self.r
        if isinstance(value,int):
            value=[value]
        if len(value)>R.W:
            raise ValueError('cost degree exceeds truncation')
        value=list(value)+[0]*(R.W-len(value))
        old=self.entry(v,i,j)[R.W:2*R.W]
        return self.add(v,i,j,[(x-y)%R.p for x,y in zip(value,old)])

    def walk(self,v,i,j,k,c=0):
        return self.r.coeff(self.entry(v,i,j),k,c)

    def closed(self,v,k,c=0):
        return self.r.coeff(self.v[v].traces,k,c)

    def characteristic(self,v,k,c=0):
        return self.r.coeff(self.v[v].det,k,c)

    def zeta_coefficient(self,v,k,c=0):
        return self.r.coeff(self.v[v].zeta,k,c)

    def determinant_after(self,v,i,j,delta):
        """Hypothetical A[i,j]+=delta, without creating a version."""
        R=self.r
        pivot=R.sub(R.one,R.mul(R.ztimes(delta),self.entry(v,j,i)))
        return R.mul(self.v[v].det,pivot)

    def audit(self):
        """Structural tests of all budgets (not a formal proof)."""
        U=len(self.v)-1
        assert self.micro_builds<=U//self.b
        assert self.major_builds<=U//self.B
        assert self.desc_builds<=2*U
        assert self.desc_builds==sum((x.primary is not None)+(x.secondary is not None) for x in self.v)
        for idx,node in enumerate(self.v):
            d=node.depth
            if idx:
                assert node.primary is not None
                assert node.primary.length<2*self.b
                p=node.primary.base
                assert self.v[p].depth==max(0,(d//self.b-1)*self.b)
                assert node.primary.length==d-self.v[p].depth
            assert self.v[node.macro_base].depth==max(0,(d//self.B-1)*self.B)
            if node.micro is not None:
                assert d%self.b==0
                assert self.v[node.micro.anchor].major is not None
                assert d-self.v[node.micro.anchor].depth<2*self.B
            if node.secondary is not None:
                assert self.v[node.secondary.base].depth==(d//self.b)*self.b
        return {'updates':U,'minor':self.micro_builds,'major':self.major_builds,
                'descriptors':self.desc_builds}
