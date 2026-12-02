#!/usr/bin/env python3
"""Exact finite checks of the compiler in paper.tex; no H10 oracle used.
Requires Python 3.10+, sympy, networkx.  All constraints are integer bilinear
forms; the Hamiltonian edge projector is the rational row-space projector.
"""
from collections import defaultdict, Counter
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt, lcm
import json
from pathlib import Path
import networkx as nx
import sympy as S

D=7
T='@t'
RHO='@rho'

def form(*terms):
    """(coefficient, left index, right index)."""
    row=[0]*(D*D)
    for c,i,j in terms: row[D*i+j]+=c
    return tuple(row)
COPY=[form((1,i,j),(-1,j,i)) for i,j in combinations(range(D),2)]
NORM=form((-3,0,0),*((1,i,i) for i in range(1,D)))

def equal(i,j): return form((1,i,0),(-1,0,j))

class Circuit:
    def __init__(self,inputs): self.inputs=list(inputs); self.gates=[]
    def gate(self,op,*args):
        z='@g'+str(len(self.gates)); self.gates.append((z,op,args)); return z
    def const(self,c):
        if c in (0,1): return self.gate('const',c)
        if c<0: return self.gate('sub',self.const(0),self.const(-c))
        x=self.const(1)
        for bit in bin(c)[3:]:
            x=self.gate('add',x,x)
            if bit=='1': x=self.gate('add',x,self.const(1))
        return x
    def add(self,x,y): return self.gate('add',x,y)
    def sub(self,x,y): return self.gate('sub',x,y)
    def mul(self,x,y): return self.gate('mul',x,y)
    def evaluate(self,values,mod=None):
        values=dict(values)
        for z,op,args in self.gates:
            if op=='const': v=args[0]
            else:
                x,y=map(values.__getitem__,args)
                v={'add':lambda:x+y,'sub':lambda:x-y,'mul':lambda:x*y}[op]()
            values[z]=v if mod is None else v%mod
        return values
    def selector(self,f):
        # h=s^3-s-1, j=s^2-s+6, g=h*j
        s='@s'; self.inputs.append(s)
        s2=self.mul(s,s); h=self.sub(self.sub(self.mul(s2,s),s),self.const(1))
        j=self.add(self.sub(s2,s),self.const(6)); g=self.mul(h,j)
        return [self.mul(g,f),self.mul(s,g)]

class Compiler:
    def __init__(self,c,outputs):
        self.blocks=[]; self.macros=[]; self.edges=[]; self.wires=[]; self.occ=defaultdict(list)
        self.scale=self.block((T,RHO),[form((1,1,0),(2,2,2),(-1,0,0))]); self.macro(self.scale)
        self.port(self.scale,1,'L')
        for z,op,args in c.gates:
            if op=='const':
                a=self.block((T,z),[form((1,2,0),(-args[0],1,0))]); self.macro(a)
                self.port(a,1,'L'); self.port(a,2,'R')
            elif op in ('add','sub'):
                x,y=args; a=self.block((x,y)); b=self.block((z,None))
                self.splitmacro(a,b)
                self.edges.append((self.site(a,'L'),self.site(b,'R'),[form((1,1,0),(1 if op=='add' else -1,2,0),(-1,0,1))]))
                self.port(a,1,'R'); self.port(a,2,'L'); self.port(b,1,'R')
            elif op=='mul':
                x,y=args; a=self.block((x,z)); b=self.block((y,T)); self.splitmacro(a,b)
                self.edges.append((self.site(a,'L'),self.site(b,'R'),[form((1,1,1),(-1,2,2))]))
                self.port(a,1,'R'); self.port(a,2,'L'); self.port(b,1,'R'); self.port(b,2,'L')
            else: raise ValueError(op)
        for z in outputs:
            a=self.block((z,None),[form((1,1,0))]); self.macro(a); self.port(a,1,'L')
        # One occurrence block per incidence.  Equality chains cap fanout.
        for var,ports in self.occ.items():
            prev=None
            for site,slot in ports:
                a=self.block((var,None)); self.macro(a)
                if prev is not None: self.wire(self.site(prev,'L'),1,self.site(a,'R'),1)
                if site%2==0: self.wire(site,slot,self.site(a,'R'),1)
                else: self.wire(self.site(a,'L'),1,site,slot)
                prev=a
        self.original_wire_count=len(self.wires)
        self.planarize()
    @staticmethod
    def site(a,side): return 2*a+(side=='R')
    def block(self,slots,extra=()):
        a=len(self.blocks); self.blocks.append(tuple(slots))
        zero=[form((1,i,0)) for i,v in enumerate(slots,1) if v is None]
        self.edges.append((2*a,2*a+1,COPY+[NORM]+zero+list(extra)))
        return a
    def macro(self,a): self.macros.append([2*a,2*a+1])
    def splitmacro(self,a,b): self.macros.append([2*a+1,2*a,2*b+1,2*b])
    def port(self,a,i,side): self.occ[self.blocks[a][i-1]].append((self.site(a,side),i))
    def wire(self,L,i,R,j):
        assert L%2==0 and R%2==1
        self.wires.append((L,i,R,j))
    def planarize(self):
        # Assign each external wire endpoint a distinct x coordinate at y=0.
        incident=defaultdict(list)
        for w,(a,i,b,j) in enumerate(self.wires):
            incident[a].append((w,0)); incident[b].append((w,1))
        xp={}; x=0
        for macro in self.macros:
            for v in macro:
                for p in incident[v]: xp[p]=x; x+=1
                x+=1
            x+=1
        routes=[(xp[w,0],xp[w,1],w+1) for w in range(len(self.wires))]
        crossings=defaultdict(list)
        # A low horizontal crosses either vertical leg of a higher wire.
        for low,(a,b,h) in enumerate(routes):
            for high in range(low+1,len(routes)):
                c,d,k=routes[high]
                for xx in (c,d):
                    if min(a,b)<xx<max(a,b):
                        vi=self.wires[low]; vj=self.wires[high]
                        v1=self.blocks[vi[0]//2][vi[1]-1]; v2=self.blocks[vj[0]//2][vj[1]-1]
                        # wires transport a single variable from an occurrence to a gate
                        assert v1==self.blocks[vi[2]//2][vi[3]-1]
                        assert v2==self.blocks[vj[2]//2][vj[3]-1]
                        block=self.block((v1,v2))
                        crossings[low].append((h+abs(xx-a),block,1))
                        distance=h if xx==c else k+abs(d-c)+(k-h)
                        crossings[high].append((distance,block,2))
        segments=[]
        for w,(L,i,R,j) in enumerate(self.wires):
            cur,slot=L,i
            for _,block,k in sorted(crossings[w]):
                segments.append((cur,slot,2*block+1,k)); cur,slot=2*block,k
            segments.append((cur,slot,R,j))
        multiplicities=Counter((L,R) for L,i,R,j in segments)
        existing={(L,R) for L,R,_ in self.edges}
        self.subdivision_count=0
        for L,i,R,j in segments:
            if multiplicities[L,R]>1 or (L,R) in existing:
                v=self.blocks[L//2][i-1]
                assert v==self.blocks[R//2][j-1]
                a=self.block((v,None)); self.subdivision_count+=1
                self.edges.extend([(L,2*a+1,[equal(i,1)]),(2*a,R,[equal(1,j)])])
            else:
                self.edges.append((L,R,[equal(i,j)]))
        self.crossing_count=sum(map(len,crossings.values()))//2
    def check_graph(self):
        G=nx.Graph(); G.add_nodes_from(range(2*len(self.blocks)))
        for a,b,rows in self.edges:
            assert a%2==0 and b%2==1 and not G.has_edge(a,b)
            G.add_edge(a,b)
        assert max(dict(G.degree()).values())<=3
        assert nx.is_bipartite(G) and nx.check_planarity(G)[0]
        return G
    def check(self,vs,mod=None):
        for a,b,rows in self.edges:
            u,v=vs[a//2],vs[b//2]
            for row in rows:
                f=sum(c*u[i//D]*v[i%D] for i,c in enumerate(row) if c)
                if mod is not None: assert f%mod==0
                elif isinstance(f,S.Basic): assert S.simplify(f)==0,(a,b,f)
                else: assert f==0,(a,b,f)
    def fallback(self):
        vs=[]
        for i,slots in enumerate(self.blocks):
            if i==self.scale: vs.append([1,0,S.sqrt(2)/2,1,1,Q(1,2),Q(1,2)])
            else: vs.append([1,0,0,1,1,1,0])
        return vs
    def rational_witness(self,vals):
        vals=dict(vals); m=max([abs(Q(v)) for v in vals.values()]+[1])
        for b in range(2,200):
            den=2**b; r=Q(isqrt(2**(2*b-1)),den); t=1-2*r*r
            if 0<t*m<Q(1,2): break
        else: raise RuntimeError('test witness scale search limit')
        vals={k:t*Q(v) for k,v in vals.items()}; vals[T]=t; vals[RHO]=r
        vs=[]
        for slots in self.blocks:
            x,y=[Q(0) if k is None else vals[k] for k in slots]
            den=lcm(x.denominator,y.denominator)
            n=3*den*den-int(x*den)**2-int(y*den)**2
            assert n>=0
            vs.append([Q(1),x,y,*[Q(a,den) for a in four(n)]])
        self.check(vs)
        return vs
    def modular_witness(self,vals,q):
        vals=dict(vals); vals[T]=1; vals[RHO]=0
        pairs={ (a*a+b*b)%q:(a,b) for a in range(q) for b in range(q)}
        vs=[]
        for slots in self.blocks:
            x,y=[0 if k is None else vals[k] for k in slots]
            n=(3-x*x-y*y)%q
            for r,ab in pairs.items():
                if (n-r)%q in pairs: uv=ab+pairs[(n-r)%q]; break
            else: raise AssertionError(q)
            vs.append([1,x,y,*uv])
        self.check(vs,q); return vs
    def write_instance(self,path):
        lib={}; edges=[]
        for a,b,rows in self.edges:
            key=tuple(rows)
            if key not in lib: lib[key]=len(lib)
            edges.append([a,b,lib[key]])
        data={'dimension':D,'sites':2*len(self.blocks),'edge_types':[[list(row) for row in k] for k in lib], 'edges':edges,
              'convention':'Edge [L,R,type], local product column in lexicographic L,R order. Use P=R^T(R R^T)^(-1)R with independent rows of indicated type.'}
        path.write_text(json.dumps(data,indent=1)+'\n')
        return len(lib)

def four(n):
    for a in range(isqrt(n),-1,-1):
        r=n-a*a
        for b in range(isqrt(r),-1,-1):
            s=r-b*b
            for c in range(isqrt(s),-1,-1):
                d=isqrt(s-c*c)
                if d*d==s-c*c: return a,b,c,d
    raise AssertionError(n)

def projector(rows):
    B=S.Matrix(rows); ids=B.T.rref()[1]; R=B[list(ids),:]
    P=R.T*(R*R.T).inv()*R
    assert P==P.T and R*P==R and P.trace()==len(ids)
    return P,len(ids)

def run():
    out=[]; types={}; here=Path(__file__).resolve().parent
    for name in ['yes','no']:
        c=Circuit(['x']); x='x'; f=c.sub(c.mul(x,x),c.const(4 if name=='yes' else 2))
        outputs=c.selector(f); comp=Compiler(c,outputs); G=comp.check_graph()
        comp.check(comp.fallback())
        if name=='yes':
            vals=c.evaluate({'x':2,'@s':0}); assert all(vals[z]==0 for z in outputs)
            vs=comp.rational_witness(vals)
            assert all(sum(a*a for a in v)==4 for v in vs)
        mods=[8,9,25,49,23,121]
        for q in mods:
            s=next(s for s in range(q) if ((s**3-s-1)*(s*s-s+6))%q==0)
            vals=c.evaluate({'x':0,'@s':s},q); assert all(vals[z]==0 for z in outputs)
            comp.modular_witness(vals,q)
        for _,_,rows in comp.edges: types[tuple(rows)]=None
        count=comp.write_instance(here/(name+'_instance.json'))
        out.append({'example':name,'input':'x^2-'+('4' if name=='yes' else '2'),'sites':len(G),'edges':G.number_of_edges(), 'maximum_degree':max(dict(G.degree()).values()),'planarity_verified':True,'original_wires':comp.original_wire_count,'crossing_blocks':comp.crossing_count,'subdivision_blocks':comp.subdivision_count,'edge_types_used':count,'quadratic_field_fallback_checked':True,'rational_yes_witness_checked':name=='yes','moduli_checked':mods})
    ranks=[]
    for rows in types:
        _,rank=projector(rows); ranks.append(rank)
    data={'examples':out,'distinct_projector_types_checked':len(types),'ranks':dict(sorted(Counter(ranks).items())),'note':'Exact finite checks only, not a formal proof or a decision algorithm for rational feasibility.'}
    (here/'verification.json').write_text(json.dumps(data,indent=2)+'\n'); print(json.dumps(data,indent=2))
if __name__=='__main__': run()
