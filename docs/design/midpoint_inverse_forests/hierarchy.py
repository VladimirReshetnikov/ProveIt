"""Multi-scale implementation. Naive modular products; exact reference only."""
from dataclasses import dataclass
from typing import Optional
from reference import Matrix, Edit, Version, gauss, mv, vm

@dataclass(frozen=True)
class Factor:
    base: int             # version ID at immediately coarser level
    left: Matrix         # n by t
    right: Matrix        # t by n

class HierarchicalInverse:
    def __init__(self, a: Matrix, p: int, radii: tuple[int, ...]):
        assert a and all(len(row)==len(a) for row in a)
        assert radii and all(x>=y>=1 for x,y in zip(radii,radii[1:])) and radii[-1]>=1
        self.n,self.p,self.radii=len(a),p,radii
        c,det=gauss(a,p)
        self.versions=[Version(None,0,None,0,(),(),det)]
        self.marks=[{0:c}]+[{0:Factor(0,tuple(() for _ in a),())} for _ in radii[1:]]
        self.charges=[set() for _ in radii]
        self.rebases=0; self.max_tail=0; self.rejected=0; self.noops=0

    def nearest(self, v, level):
        path=[]
        while v not in self.marks[level]:
            path.append(v); v=self.versions[v].parent
        return v,tuple(reversed(path))

    def edits(self,path):
        return tuple(self.versions[v].edit for v in path)

    def entry(self, level, base, i, j):
        f=self.marks[level][base]
        if level==0: return f[i][j]
        return (self.entry(level-1,f.base,i,j)-sum(x*r[j] for x,r in zip(f.left[i],f.right)))%self.p

    def _factor(self,v,baselevel):
        a,path=self.nearest(v,baselevel)
        ed=self.edits(path); n,p=self.n,self.p
        t=len(ed)
        if not t: return Factor(a,tuple(() for _ in range(n)),())
        # In the paper these two submatrices are extracted by rectangular MM.
        l=tuple(tuple(self.entry(baselevel,a,i,e[0]) for e in ed) for i in range(n))
        w=tuple(tuple(e[2]*self.entry(baselevel,a,e[1],j)%p for j in range(n)) for e in ed)
        h=tuple(tuple((int(s==u)+w[s][ed[u][0]])%p for u in range(t)) for s in range(t))
        k,_=gauss(h,p)
        r=tuple(tuple(sum(k[s][u]*w[u][j] for u in range(t))%p for j in range(n)) for s in range(t))
        return Factor(a,l,r)

    def _mark(self,v,level):
        _,path=self.nearest(v,level); h=self.radii[level]
        assert len(path)<=2*h
        if len(path)<2*h: return
        m=path[h-1]; charge=set(path[h:])
        assert not (charge & self.charges[level]); self.charges[level].update(charge)
        if level==0:
            f=self._factor(m,0); c=self.marks[0][f.base]
            self.marks[0][m]=tuple(tuple((c[i][j]-sum(x*r[j] for x,r in zip(f.left[i],f.right)))%self.p
                                        for j in range(self.n)) for i in range(self.n))
        else:
            self.marks[level][m]=self._factor(m,level-1)

    def determinant(self,v): return self.versions[v].det

    def inverse_entry(self,v,i,j):
        z=self.versions[v]; g=lambda x,y:self.entry(len(self.radii)-1,z.base,x,y)
        l=tuple(g(i,e[0]) for e in z.tail)
        r=tuple(e[2]*g(e[1],j)%self.p for e in z.tail)
        return (g(i,j)-sum(x*y for x,y in zip(l,mv(z.k,r,self.p))))%self.p

    def add(self,v,i,j,delta)->Optional[int]:
        p=self.p; delta%=p
        if not delta: self.noops+=1; return v
        z=self.versions[v]; level=len(self.radii)-1
        a,path=self.nearest(v,level)
        cut=self.versions[a].depth-self.versions[z.base].depth
        assert 0<=cut<=len(z.tail)
        tail=z.tail[cut:]; assert tail==self.edits(path)
        k=tuple(row[cut:] for row in z.k[cut:])
        g=lambda x,y:self.entry(level,a,x,y)
        col=tuple(dt*g(jt,i)%p for it,jt,dt in tail)
        row=tuple(delta*g(j,it)%p for it,jt,dt in tail)
        x,y=mv(k,col,p),vm(row,k,p)
        s=(1+delta*g(j,i)-sum(u*w for u,w in zip(row,x)))%p
        if not s: self.rejected+=1; return None
        si=pow(s,-1,p)
        kk=tuple(tuple((k[r][c]+x[r]*y[c]*si)%p for c in range(len(k)))+(-x[r]*si%p,) for r in range(len(k)))
        kk+=(tuple(-t*si%p for t in y)+(si,),)
        tail+=((i,j,delta),); self.rebases+=int(cut>0)
        self.max_tail=max(self.max_tail,len(tail)); assert len(tail)<=2*self.radii[-1]
        w=len(self.versions); self.versions.append(Version(v,z.depth+1,(i,j,delta),a,tail,kk,z.det*s%p))
        for lev in range(len(self.radii)): self._mark(w,lev)
        return w
