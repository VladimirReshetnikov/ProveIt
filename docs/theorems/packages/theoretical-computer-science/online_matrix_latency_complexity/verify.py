#!/usr/bin/env python3
"""Exact finite checks for causal rank transfer, reverse AD, and latency exponents.
No fast matrix multiplication implementation or upstream theorem verification.
Uses only the Python standard library.
"""
from fractions import Fraction as F
from random import Random
from itertools import product

rng = Random(20261202)

def zeros(n): return [F(0)] * n

def dot(a,b): return sum((x*y for x,y in zip(a,b)),F(0))

def matmul(A,B): return [[dot(row,col) for col in zip(*B)] for row in A]

def transpose(A): return list(map(list,zip(*A)))

def neg(A): return [[-x for x in r] for r in A]

def inv(A):
    n=len(A)
    B=[list(map(F,r))+[F(i==j) for j in range(n)] for i,r in enumerate(A)]
    for i in range(n):
        p=next(j for j in range(i,n) if B[j][i]); B[i],B[p]=B[p],B[i]
        d=B[i][i]; B[i]=[x/d for x in B[i]]
        for j in range(n):
            if i!=j:
                d=B[j][i]; B[j]=[x-d*y for x,y in zip(B[j],B[i])]
    return [r[n:] for r in B]

# Local primitive values, gradient, Hessian. 'mix' has a genuinely nontrivial Hessian.
def primitive(op, v):
    x=v[0]
    if op=='inv': return 1/x,[-1/x**2],[[2/x**3]]
    if op=='sq': return x*x,[2*x],[[F(2)]]
    y=v[1]
    if op=='add': return x+y,[F(1),F(1)],[[F(0),F(0)],[F(0),F(0)]]
    if op=='sub': return x-y,[F(1),F(-1)],[[F(0),F(0)],[F(0),F(0)]]
    if op=='mul': return x*y,[y,x],[[F(0),F(1)],[F(1),F(0)]]
    if op=='mix': return x*x*y+x*y*y,[2*x*y+y*y,x*x+2*x*y],[[2*y,2*x+2*y],[2*x+2*y,2*x]]
    raise ValueError(op)

class Graph:
    def __init__(self,p,x):
        self.p,self.x=p,x
        self.val=[]; self.parents=[]; self.first=[]; self.second=[]; self.P=[]; self.X=[]
    def inp(self,val, dp=None,dx=None):
        i=len(self.val); self.val.append(F(val)); self.parents.append(None)
        self.first.append([]); self.second.append([])
        self.P.append(list(map(F,dp)) if dp is not None else zeros(self.p))
        self.X.append(list(map(F,dx)) if dx is not None else zeros(self.x)); return i
    def gate(self,op,*w):
        i=len(self.val); v,f,h=primitive(op,[self.val[j] for j in w]); self.val.append(v)
        self.parents.append(w); self.first.append(f); self.second.append(h)
        self.P.append([dot(f,[self.P[j][l] for j in w]) for l in range(self.p)])
        self.X.append([dot(f,[self.X[j][l] for j in w]) for l in range(self.x)])
        return i
    def sum(self, ws):
        if not ws: return self.inp(0)
        z=ws[0]
        for w in ws[1:]: z=self.gate('add',z,w)
        return z
    def directional_jet(self, outputs, u,v):
        """Independent forward chain-rule computation of directional mixed jets."""
        H=[]
        for g,w in enumerate(self.parents):
            if w is None: H.append(F(0)); continue
            p=[dot(self.P[i],u) for i in w]; x=[dot(self.X[i],v) for i in w]
            H.append(dot(self.first[g],[H[i] for i in w])+dot(p,[dot(r,x) for r in self.second[g]]))
        return [H[o] for o in outputs]
    def adjoints(self,outputs):
        """Gradient of sum, with any intermediate scalar treated by chain rule."""
        d=zeros(len(self.val))
        for o in outputs: d[o]+=1
        for g in reversed(range(len(self.val))):
            w=self.parents[g]
            if w is not None:
                for j,f in zip(w,self.first[g]): d[j]+=d[g]*f
        return d
    def decomposition(self,outputs):
        """Explicit rank-one terms (linear form in P, in X, output coefficients)."""
        adj=[self.adjoints([o]) for o in outputs]; terms=[]
        for g,w in enumerate(self.parents):
            if w is None: continue
            for i,j in product(range(len(w)),repeat=2):
                h=self.second[g][i][j]
                c=[h*d[g] for d in adj]
                if any(c) and any(self.P[w[i]]) and any(self.X[w[j]]):
                    terms.append((self.P[w[i]],self.X[w[j]],c))
        return terms
    def check(self,outputs, u,v, expected=None):
        terms=self.decomposition(outputs)
        assert len(terms)<=4*sum(w is not None for w in self.parents)
        got=zeros(len(outputs))
        for p,x,c in terms:
            z=dot(p,u)*dot(x,v)
            got=[a+z*b for a,b in zip(got,c)]
        assert got==self.directional_jet(outputs,u,v)
        if expected is not None: assert got==expected, (got,expected)


def randvec(n): return [F(rng.randint(-3,3),rng.randint(1,4)) for _ in range(n)]

def flatten(A): return [x for r in A for x in r]

def eye(n,i): return [F(j==i) for j in range(n)]

# Arbitrary P-only advice: encode A through nonlinear scalar functions, then recover A.
# Treat advice wires as zero-cost, with their exact first derivatives, not as independent constants.
def test_products():
    checks=0
    for m,k,b in product(range(1,4),repeat=3):
        p=m*k; x=k*b; G=Graph(p,x)
        A=[rng.randint(-4,4) for _ in range(p)]
        # Advice: (A+5)^2 and A+5. Online decode A by division then subtract 5.
        adv1=[G.inp((a+5)**2,[2*(a+5)*e for e in eye(p,i)]) for i,a in enumerate(A)]
        adv2=[G.inp(a+5,eye(p,i)) for i,a in enumerate(A)]
        five=G.inp(5)
        AW=[G.gate('sub',G.gate('mul',s,G.gate('inv',t)),five) for s,t in zip(adv1,adv2)]
        B=[G.inp(rng.randint(-4,4),dx=eye(x,j)) for j in range(x)]
        Y=[G.sum([G.gate('mul',AW[i*k+h],B[h*b+j]) for h in range(k)]) for i in range(m) for j in range(b)]
        for _ in range(5):
            u=randvec(p);v=randvec(x)
            expected=flatten(matmul([u[i*k:(i+1)*k] for i in range(m)],[v[i*b:(i+1)*b] for i in range(k)]))
            G.check(Y,u,v,expected); checks+=1
        # Separate x coordinates for scalar bilinear query; compare reverse gradient to vector output.
        X=[G.inp(rng.randint(-4,4)) for _ in range(m*b)]
        scores=[G.sum([G.gate('mul',X[i*b+j],Y[i*b+j]) for i in range(m)]) for j in range(b)]
        d=G.adjoints(scores)
        assert [d[xi] for xi in X]==[G.val[y] for y in Y]; checks+=1
    return checks


def test_random_graphs():
    count=0
    for _ in range(100):
        G=Graph(3,4)
        for _ in range(4): G.inp(rng.randint(-2,2),dp=randvec(3))
        for _ in range(5): G.inp(rng.randint(-2,2),dx=randvec(4))
        for _ in range(12):
            a,b=rng.sample(range(len(G.val)),2)
            G.gate(rng.choice(['add','sub','mul','mix']),a,b)
        outputs=rng.sample(range(len(G.val)),3)
        G.check(outputs,randvec(3),randvec(4)); count+=1
    return count


def test_symmetric():
    count=0
    for n in range(2,8):
        l=n//2
        for b in range(1,4):
            X=[[F(rng.randint(-3,3),10*n) for _ in range(n)] for _ in range(n)]
            A=[[F(i==j)+z for j,z in enumerate(r)] for i,r in enumerate(matmul(X,transpose(X)))]
            Ai=inv(A)
            Z=[randvec(l) for _ in range(l)]; V=[randvec(b) for _ in range(l)]
            K=[[F(0) for _ in range(n)] for _ in range(n)]
            for i,j in product(range(l),repeat=2): K[i][l+j]=K[l+j][i]=Z[i][j]
            U=neg(matmul(matmul(A,K),A))
            dInv=neg(matmul(matmul(Ai,U),Ai)); assert dInv==K
            padded=[[F(0)]*b for _ in range(l)]+V+[[F(0)]*b for _ in range(n-2*l)]
            assert matmul(dInv,padded)[:l]==matmul(Z,V)
            # Reverse-mode quadratic gradient with a symmetric fixed matrix.
            G=Graph(1,1); Y=[G.inp(rng.randint(-2,2)) for _ in range(n)]
            terms=[]
            for i,j in product(range(n),repeat=2):
                terms.append(G.gate('mul',G.inp(Ai[i][j]),G.gate('mul',Y[i],Y[j])))
            out=G.sum(terms); d=G.adjoints([out]); expect=matmul(Ai,[[G.val[y]] for y in Y])
            assert [d[y] for y in Y]==[2*r[0] for r in expect]; count+=1
    return count


def test_windows():
    count=0
    for q in range(1,121):
        for b in range(1,q+1):
            cover=[0]*(q+1)
            for s in range(1,1+b*(q//b),b):
                end=min(q,s+2*b-2)
                assert s+b-1<=q
                for t in range(s,s+b): assert s<=t<=min(q,t+b-1)<=end
                for t in range(s,end+1): cover[t]+=1
            assert max(cover)<=2 and F(q//b,2)>=F(q,4*b)
            # Upper-bound batching: all deadlines, including partial last batch.
            for t in range(1,q+1):
                release=min(q,b*((t-1)//b+1)); assert t<=release<=min(q,t+b-1)
            count+=1
    return count


def omega(u,v,b):
    x,y,z=sorted((u,v,b),reverse=True)
    return x+y+(max(F(0),(x+y)*z-x*y)**2/(4*x*y*z) if z else 0)

def gamma(u,v,b):
    u,v=sorted((u,v),reverse=True)
    lo=u*v/(u+v)
    hi=u*v/(u-v) if u>v else None
    if b<=lo: return u+v-b
    if hi is not None and b>=hi: return u
    return u+(u*v-(u-v)*b)**2/(4*u*v*b)

def test_exponents():
    count=0
    for u,v,b in product([F(i,4) for i in range(1,13)],[F(i,4) for i in range(1,13)],[F(i,8) for i in range(81)]):
        assert omega(u,v,b)-b==gamma(u,v,b)
        assert gamma(u,v,b)>=max(u,v)
        if u!=v: assert (gamma(u,v,b)==max(u,v))==(b>=u*v/abs(u-v))
        else: assert gamma(u,v,b)>u
        count+=1
    for u,v in product([F(i,4) for i in range(1,13)],repeat=2):
        u,v=sorted((u,v),reverse=True)
        lo=u*v/(u+v)
        def middle(t): return u+(u*v-(u-v)*t)**2/(4*u*v*t)
        def deriv(t): return -u*v/(4*t*t)+(u-v)**2/(4*u*v)
        assert middle(lo)==u+v-lo and deriv(lo)==-1
        if u>v:
            hi=u*v/(u-v); assert middle(hi)==u and deriv(hi)==0
        count+=1
    return count

if __name__=='__main__':
    tests=[('product tensors and scalar reverse gradients',test_products),('random nonlinear graph rank certificates',test_random_graphs),('symmetric inverse tangent and quadratic gradients',test_symmetric),('causal windows and batching schedules',test_windows),('rational exponent identities and transition derivatives',test_exponents)]
    total=0
    for title, test in tests:
        n=test();total+=n;print(f'PASS {title}: {n} cases')
    print(f'PASS total: {total} cases; exact rational arithmetic. No upstream proof or asymptotic performance checked.')
