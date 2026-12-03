#!/usr/bin/env python3
"""Exact compiler for the rank-two/rank-three rational elliptope theorem.
Input: an integer polynomial expression using +,-,*,** and identifiers.
Output: sparse homogeneous linear constraints on a correlation matrix,
rank-3 rational coordinates, and rank-2 coordinates in three quadratic fields.
All arithmetic in witness generation and verification is exact.
"""
from fractions import Fraction as F
from dataclasses import dataclass
from collections import defaultdict, Counter
from math import isqrt
import ast, argparse, json
from pathlib import Path

@dataclass(frozen=True)
class Qsqrt:
    a: F
    b: F = F(0)
    d: int = 2
    def __post_init__(self):
        object.__setattr__(self,'a',F(self.a)); object.__setattr__(self,'b',F(self.b))
    def coerce(self, x):
        if isinstance(x,Qsqrt):
            assert x.d == self.d
            return x
        return Qsqrt(F(x),F(0),self.d)
    def __add__(self,x):
        x=self.coerce(x); return Qsqrt(self.a+x.a,self.b+x.b,self.d)
    __radd__=__add__
    def __neg__(self): return Qsqrt(-self.a,-self.b,self.d)
    def __sub__(self,x): return self+-self.coerce(x)
    def __rsub__(self,x): return self.coerce(x)+-self
    def __mul__(self,x):
        x=self.coerce(x); return Qsqrt(self.a*x.a+self.d*self.b*x.b,self.a*x.b+self.b*x.a,self.d)
    __rmul__=__mul__
    def __truediv__(self,x):
        x=self.coerce(x); n=x.a*x.a-self.d*x.b*x.b
        if not n: raise ZeroDivisionError
        return self*Qsqrt(x.a/n,-x.b/n,self.d)
    def __rtruediv__(self,x): return self.coerce(x)/self
    def iszero(self): return not self.a and not self.b
    def positive_both(self):
        return self.a>0 and self.a*self.a>self.d*self.b*self.b
    def nonnegative_both(self): return self.iszero() or self.positive_both()
    def bound(self): return abs(self.a)+self.d*abs(self.b)
    def serial(self): return [str(self.a),str(self.b)]

class Circuit:
    def __init__(self): self.ops=[]; self.vars={}; self.consts={}
    def node(self,op,*args):
        k=len(self.ops); self.ops.append((op,*args)); return k
    def input(self,name):
        if name not in self.vars: self.vars[name]=self.node('input',name)
        return self.vars[name]
    def const(self,n):
        if n in self.consts:return self.consts[n]
        if n in (0,1): z=self.node(str(n))
        elif n<0: z=self.node('sub',self.const(0),self.const(-n))
        else:
            a=self.const(n//2); z=self.node('add',a,a)
            if n%2:z=self.node('add',z,self.const(1))
        self.consts[n]=z;return z
    def parse(self,t):
        if isinstance(t,ast.Name):return self.input(t.id)
        if isinstance(t,ast.Constant) and type(t.value) is int:return self.const(t.value)
        if isinstance(t,ast.UnaryOp):
            if isinstance(t.op,ast.USub):return self.node('sub',self.const(0),self.parse(t.operand))
            if isinstance(t.op,ast.UAdd):return self.parse(t.operand)
        if isinstance(t,ast.BinOp):
            if isinstance(t.op,ast.Pow):
                if not isinstance(t.right,ast.Constant) or type(t.right.value) is not int or t.right.value<0:raise ValueError('nonnegative integer exponent required')
                n=t.right.value; a=self.parse(t.left); out=self.const(1)
                while n:
                    if n&1:out=self.node('mul',out,a)
                    n//=2
                    if n:a=self.node('mul',a,a)
                return out
            for cls,op in ((ast.Add,'add'),(ast.Sub,'sub'),(ast.Mult,'mul')):
                if isinstance(t.op,cls):return self.node(op,self.parse(t.left),self.parse(t.right))
        raise ValueError('unsupported polynomial expression')
    def compile(self,expr):
        f=self.parse(ast.parse(expr,mode='eval').body)
        s=self.input('$selector'); ss=self.node('mul',s,s)
        factors=[self.node('sub',ss,self.const(d)) for d in (2,17,34)]
        return self.node('mul',f,self.node('mul',factors[0],self.node('mul',factors[1],factors[2])))
    def eval(self,inputs,d):
        vals=[]; zero=Qsqrt(0,0,d)
        for op,*args in self.ops:
            if op=='input':v=zero.coerce(inputs[args[0]])
            elif op in ('0','1'):v=zero.coerce(int(op))
            else:
                x,y=(vals[i] for i in args)
                v=x+y if op=='add' else x-y if op=='sub' else x*y
            vals.append(v)
        return vals

# Equations are lists (integer coefficient, tuple of scalar indices).
# Scalar 0 = tau; scalar 1 = alpha; scalar j+2 = scaled circuit node j.
def equations(c,out):
    yield [(1,(0,)),(1,(1,1)),(-2,())]
    for j,(op,*args) in enumerate(c.ops):
        z=j+2
        if op=='input':continue
        if op=='0':yield [(1,(z,))]
        elif op=='1':yield [(1,(z,)),(-1,(0,))]
        elif op in ('add','sub'):
            u,v=(a+2 for a in args)
            yield [(1,(z,)),(-1,(u,)),(-1 if op=='add' else 1,(v,))]
        elif op=='mul':
            u,v=(a+2 for a in args)
            yield [(1,(0,z)),(-1,(u,v))]
    yield [(1,(out+2,))]

# Gaussian integers are represented as pairs of Python integers.
def gadd(a,b):return (a[0]+b[0],a[1]+b[1])
def gmul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def laurent(eq):
    """Return support indices and coefficients of cleared equation on unit circles.
    For scalar w=4Y/(1+X), clear maximal powers of (1+X), then
    use 2Y=-i*z+i*z^-1 and 2(1+X)=2+z+z^-1.
    """
    counts=[Counter(t) for _,t in eq]; ids=sorted(set().union(*counts))
    maxima=[max(c.get(j,0) for c in counts) for j in ids]
    assert sum(maxima)<=4
    zeros=(0,)*len(ids); acc={}
    for (coef,term),counts_i in zip(eq,counts):
        p={zeros:(coef*4**len(term),0)}
        for k,j in enumerate(ids):
            e=counts_i[j]
            for is_y in [True]*e+[False]*(maxima[k]-e):
                q={}
                factors=[(-1,(0,1)),(1,(0,-1))] if is_y else [(-1,(1,0)),(0,(2,0)),(1,(1,0))]
                for a,x in p.items():
                    for shift,v in factors:
                        b=list(a);b[k]+=shift;b=tuple(b)
                        q[b]=gadd(q.get(b,(0,0)),gmul(x,v))
                p=q
        for a,x in p.items():acc[a]=gadd(acc.get(a,(0,0)),x)
    return ids,{a:x for a,x in acc.items() if x!=(0,0)}

class Compiler:
    def __init__(self,c,out):
        self.c=c;self.out=out;self.nodes=[];self.constraints=[]
        self.a=self.node('anchor0');self.b=self.node('anchor1')
        self.lin([(self.a,self.b,1)])
        self.chart=[self.node('chart',j) for j in range(len(c.ops)+2)]
        for z in self.chart:self.lin([(self.a,z,1)],'ge')
        self.one=self.prod(self.chart[1],self.conj(self.chart[1]))
        for e in equations(c,out):self.poly(e)
    def node(self,op,*args,sign=1):
        z=len(self.nodes);self.nodes.append({'op':op,'args':list(args),'sign':sign});return z
    def lin(self,terms,kind='eq'):
        a=defaultdict(int)
        for i,j,k in terms:
            assert i!=j; a[tuple(sorted((i,j)))]+=k
        t=[[i,j,k] for (i,j),k in sorted(a.items()) if k]
        assert len(t)<=162 and all(abs(k)<=32768 for _,_,k in t)
        if t:self.constraints.append({'kind':kind,'terms':t})
    def conj(self,v,sign=1):
        z=self.node('conj',v,sign=sign)
        self.lin([(self.a,z,1),(self.a,v,-1)])
        self.lin([(self.b,z,1),(self.b,v,1)])
        return z
    def swap(self,v,sign=1):
        z=self.node('swap',v,sign=sign)
        self.lin([(self.a,z,1),(self.b,v,-1)])
        self.lin([(self.b,z,1),(self.a,v,-1)])
        return z
    def prod(self,u,v):
        vp,vm=self.conj(v),self.conj(v,-1)
        wp,wm=self.swap(v),self.swap(v,-1)
        z=self.node('prod',u,v)
        self.lin([(self.a,z,2),(u,vp,-1),(u,vm,-1)])
        self.lin([(self.b,z,2),(u,wp,-1),(u,wm,-1)])
        return z
    def poly(self,e):
        ids,p=laurent(e); terms=[]
        for exps,(a,b) in sorted(p.items()):
            factors=[]
            for j,k in zip(ids,exps):
                v=self.chart[j]
                if k<0:v=self.conj(v)
                factors.extend([v]*abs(k))
            if not factors:z=self.one
            else:
                z=factors[0]
                for v in factors[1:]:z=self.prod(z,v)
            if a:terms.append((self.a,z,a))
            if b:terms.append((self.b,z,-b))
        self.lin(terms)
    def rank3(self):
        return [[1,0,0],[0,1,0]]+[[0,0,n['sign']] for n in self.nodes[2:]]
    def rank2(self,inputs,d):
        vals=self.c.eval(inputs,d)
        if not vals[self.out].iszero():raise ValueError('not a root of selector times polynomial')
        M=max([F(1)]+[v.bound() for v in vals]);D=1
        while True:
            alpha=F(isqrt(2*D*D),D);tau=2-alpha*alpha
            if 0<tau<1/(1+M):break
            D*=2
        q=Qsqrt(0,0,d); scalars=[q.coerce(tau),q.coerce(alpha)]+[tau*v for v in vals]
        V=[]
        for n in self.nodes:
            op=n['op'];args=n['args']
            if op=='anchor0':pair=(q.coerce(1),q)
            elif op=='anchor1':pair=(q,q.coerce(1))
            elif op=='chart':
                t=scalars[args[0]]; den=16+t*t;pair=((16-t*t)/den,8*t/den)
            elif op=='conj':
                x,y=V[args[0]];pair=(x,-y)
            elif op=='swap':
                x,y=V[args[0]];pair=(y,x)
            elif op=='prod':
                x,y=V[args[0]];u,v=V[args[1]];pair=(x*u-y*v,x*v+y*u)
            V.append(pair)
        return V
    def check(self,V,quadratic=False):
        def dot(i,j):return sum((a*b for a,b in zip(V[i],V[j])),0)
        for i in range(len(V)):
            u=dot(i,i)-1;assert u.iszero() if quadratic else u==0
        for c in self.constraints:
            u=sum((k*dot(i,j) for i,j,k in c['terms']),0)
            if c['kind']=='eq':assert u.iszero() if quadratic else u==0
            else:assert u.nonnegative_both() if quadratic else u>=0
        return True
    def export(self,expr,rational_root=None):
        V3=self.rank3();self.check(V3)
        certs={}
        for d in (2,17,34):
            inp={k:0 for k in self.c.vars};inp['$selector']=Qsqrt(0,1,d)
            V=self.rank2(inp,d);self.check(V,True)
            certs[str(d)]=[[x.serial() for x in v] for v in V]
        out={'polynomial':expr,'matrix_order':len(self.nodes),'constraints':self.constraints,
             'anchors':[self.a,self.b],'rank3_coordinates':V3,'quadratic_rank2_coordinates':certs,
             'circuit':self.c.ops,'output':self.out,'node_semantics':self.nodes,
             'conventions':'diagonal = 1; PSD; terms [i,j,coefficient] use zero-based indices, eq = 0, ge >= 0; quadratic pair [a,b] denotes a+b*sqrt(d)'}
        if rational_root is not None:
            inp={k:F(rational_root[k]) for k in self.c.vars if k!='$selector'};inp['$selector']=0
            V=self.rank2(inp,2);self.check(V,True);assert all(not x.b for v in V for x in v)
            out['rational_rank2_coordinates']=[[str(x.a) for x in v] for v in V]
        return out

def build(expr,root=None):
    c=Circuit();out=c.compile(expr);return Compiler(c,out).export(expr,root)

def verify_export(obj):
    """Independent certificate verifier: uses only matrix order, constraints and coordinates."""
    n=obj['matrix_order'];cons=obj['constraints']
    def check(V,quadratic):
        assert len(V)==n
        def dot(i,j):return sum((a*b for a,b in zip(V[i],V[j])),0)
        for i in range(n):
            r=dot(i,i)-1; assert r.iszero() if quadratic else r==0
        for c in cons:
            r=sum((k*dot(i,j) for i,j,k in c['terms']),0)
            if c['kind']=='eq':assert r.iszero() if quadratic else r==0
            else:assert r.positive_both() if quadratic else r>=0
    V3=obj['rank3_coordinates'];assert all(len(v)==3 for v in V3);check(V3,False)
    assert V3[0]==[1,0,0] and V3[1]==[0,1,0] and any(v==[0,0,1] for v in V3)
    for d in (2,17,34):
        V=[[Qsqrt(F(a),F(b),d) for a,b in v] for v in obj['quadratic_rank2_coordinates'][str(d)]]
        assert all(len(v)==2 for v in V);check(V,True)
        assert V[0]==[Qsqrt(1,0,d),Qsqrt(0,0,d)] and V[1]==[Qsqrt(0,0,d),Qsqrt(1,0,d)]
        # The rational interior point (I + trace-average Gram)/2;
        # no dense matrix is needed for its constraint verification.
        def interior(i,j):
            return (F(int(i==j))+sum((a*b for a,b in zip(V[i],V[j])),0).a)/2
        for con in cons:
            v=sum(k*interior(i,j) for i,j,k in con['terms'])
            assert v==0 if con['kind']=='eq' else v>0
    if 'rational_rank2_coordinates' in obj:
        V=[[F(x) for x in v] for v in obj['rational_rank2_coordinates']];assert all(len(v)==2 for v in V);check(V,False)
        assert V[0]==[1,0] and V[1]==[0,1]
    return True

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('polynomial',nargs='?');p.add_argument('-o','--output');p.add_argument('--root',help='JSON mapping of polynomial variables to a known rational root');p.add_argument('--verify',help='verify certificates in existing JSON');a=p.parse_args()
    if a.verify:
        obj=json.loads(Path(a.verify).read_text());verify_export(obj); print('verified',a.verify,obj['matrix_order'],len(obj['constraints']))
    else:
        if not a.polynomial or not a.output:p.error('polynomial and --output required')
        obj=build(a.polynomial,json.loads(a.root) if a.root else None);verify_export(obj)
        Path(a.output).write_text(json.dumps(obj,separators=(',',':'))+'\n');print('verified and wrote',a.output,obj['matrix_order'],len(obj['constraints']))
