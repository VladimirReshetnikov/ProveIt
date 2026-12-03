"""Undirected graph specialization of SpectralJet via Ihara--Bass."""
from dataclasses import dataclass
from spectraljet import Ring, SpectralJet


@dataclass(frozen=True, slots=True)
class GraphVersion:
    internal: int
    edges: int
    factor: tuple
    det: tuple
    traces: tuple
    zeta: tuple


class NonbacktrackingJet:
    def __init__(self,A,p,K,b=2,B=4):
        n=len(A)
        if not n or any(len(row)!=n for row in A) or any(
            A[i][j] not in (0,1) or A[i][j]!=A[j][i] or (i==j and A[i][j])
            for i in range(n) for j in range(n)):
            raise ValueError('A must represent a simple undirected graph')
        self.n=n
        R=self.r=Ring(p,K)
        z=R.ztimes(1); self.z=z; self.z2=R.mul(z,z)
        self.u=R.sub(R.one,self.z2); self.uinv=R.inv_unit(self.u)
        M=[]
        for i,row in enumerate(A):
            deg=sum(row)
            M.append([R.add(R.sub(R.one if i==j else R.zero,
                                  z if A[i][j] else R.zero),
                            R.mul(R.const(deg-1),self.z2) if i==j else R.zero)
                      for j in range(n)])
        self.core=SpectralJet(M,p,K,0,b,B,matrix_is_series=True)
        m=sum(sum(row) for row in A)//2
        e=m-n; base=self.u if e>=0 else self.uinv
        f=R.one; e=abs(e)
        while e:
            if e&1:
                f=R.mul(f,base)
            base=R.mul(base,base); e//=2
        det=R.mul(f,self.core.v[0].det)
        self.v=[GraphVersion(0,m,f,det,R.trace_series(det,2*m),R.inv_unit(det))]

    def toggle(self,v,i,j):
        if not (0<=v<len(self.v) and 0<=i<self.n and 0<=j<self.n and i!=j):
            raise ValueError('invalid graph toggle')
        R=self.r; old=self.v[v]; x=old.internal
        s=1 if self.core.entry(x,i,j)[1]==0 else -1
        off=R.mul(R.const(-s),self.z); diag=R.mul(R.const(s),self.z2)
        for a,b,d in [(i,j,off),(j,i,off),(i,i,diag),(j,j,diag)]:
            x=self.core.add_raw(x,a,b,d)
        m=old.edges+s
        f=R.mul(old.factor,self.u if s==1 else self.uinv)
        det=R.mul(f,self.core.v[x].det)
        self.v.append(GraphVersion(x,m,f,det,R.trace_series(det,2*m),R.inv_unit(det)))
        return len(self.v)-1

    def entry(self,v,i,j):
        return self.r.mul(self.u,self.core.entry(self.v[v].internal,i,j))

    def cyclic_closed(self,v,k):
        return self.r.coeff(self.v[v].traces,k)

    def characteristic(self,v,k):
        return self.r.coeff(self.v[v].det,k)

    def zeta_coefficient(self,v,k):
        return self.r.coeff(self.v[v].zeta,k)


@dataclass(frozen=True, slots=True)
class WeightedVersion:
    internal: int
    factor: tuple
    det: tuple
    traces: tuple
    zeta: tuple


class WeightedNonbacktrackingJet:
    """All ordered pairs of distinct vertices are potential arcs.

    A[i,j](t) is a weight polynomial; zero is an absent arc. A single
    assignment changes both off-diagonals and two diagonals of a reduced
    vertex-sized rational-series matrix. Trace at k=0 counts potential arcs;
    all positive coefficients count actual weighted cyclic walks.
    """
    def __init__(self,A,p,K,C=0,b=2,B=4):
        n=len(A)
        if not n or any(len(row)!=n for row in A):
            raise ValueError('require square matrix')
        self.n=n; R=self.r=Ring(p,K,C)
        if any(R.ztimes(A[i][i])!=R.zero for i in range(n)):
            raise ValueError('self loops are excluded')
        M=[[R.one if i==j else R.zero for j in range(n)] for i in range(n)]
        f=R.one
        for i in range(n):
            for j in range(i+1,n):
                d,u,v,g=self._pair(R.ztimes(A[i][j]),R.ztimes(A[j][i]))
                f=R.mul(f,d); M[i][j]=u; M[j][i]=v
                M[i][i]=R.add(M[i][i],g); M[j][j]=R.add(M[j][j],g)
        self.core=SpectralJet(M,p,K,C,b,B,matrix_is_series=True)
        det=R.mul(f,self.core.v[0].det)
        self.v=[WeightedVersion(0,f,det,R.trace_series(det,n*(n-1)),R.inv_unit(det))]

    def _pair(self,a,b):
        R=self.r
        ab=R.mul(a,b); d=R.sub(R.one,ab); inv=R.inv_unit(d)
        return d,R.neg(R.mul(a,inv)),R.neg(R.mul(b,inv)),R.mul(ab,inv)

    def assign(self,v,i,j,value):
        if not (0<=v<len(self.v) and 0<=i<self.n and 0<=j<self.n and i!=j):
            raise ValueError('invalid weighted arc assignment')
        R=self.r; old=self.v[v]; x=old.internal
        # z^1 coefficient of the reduced inverse is the original arc weight.
        a=R.ztimes(self.core.entry(x,i,j)[R.W:2*R.W]); b=R.ztimes(self.core.entry(x,j,i)[R.W:2*R.W])
        d,u,w,g=self._pair(a,b)
        d2,u2,w2,g2=self._pair(R.ztimes(value),b)
        dg=R.sub(g2,g)
        for s,t,h in [(i,j,R.sub(u2,u)),(j,i,R.sub(w2,w)),(i,i,dg),(j,j,dg)]:
            x=self.core.add_raw(x,s,t,h)
        factor=R.mul(old.factor,R.mul(d2,R.inv_unit(d)))
        det=R.mul(factor,self.core.v[x].det)
        self.v.append(WeightedVersion(x,factor,det,R.trace_series(det,self.n*(self.n-1)),R.inv_unit(det)))
        return len(self.v)-1

    def entry(self,v,i,j):
        return self.core.entry(self.v[v].internal,i,j)

    def cyclic_closed(self,v,k,c=0):
        return self.r.coeff(self.v[v].traces,k,c)

    def characteristic(self,v,k,c=0):
        return self.r.coeff(self.v[v].det,k,c)

    def zeta_coefficient(self,v,k,c=0):
        return self.r.coeff(self.v[v].zeta,k,c)
