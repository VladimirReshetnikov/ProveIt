#!/usr/bin/env python3
"""Exact finite audit of the frame jet, Hessians, and trace estimator.
Requires SymPy; no fast-MM backend, numerical differentiation or network.
"""
import itertools
import random
import sympy as sp

rng = random.Random(20261203)
checks = {}

def check(group, truth):
    assert truth, group
    checks[group] = checks.get(group, 0) + 1

# Jets: dictionary indexed by bit mask, coefficients are SymPy matrices.
# Non-overlapping masks multiply; repeated parameters are killed.
def jadd(a, b):
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, sp.zeros(*v.shape)) + v
    return out

def jscale(a, c):
    return {k: c*v for k,v in a.items()}

def jmul(a, b):
    out = {}
    for i,x in a.items():
        for j,y in b.items():
            if i & j == 0:
                v = x*y
                out[i|j] = out.get(i|j, sp.zeros(*v.shape)) + v
    return out

def jt(a):
    return {i: x.T for i,x in a.items()}

def jtrace(a):
    return {i: sp.trace(x) for i,x in a.items()}

def jpow(a,k):
    r = {0:sp.eye(a[0].rows)}
    for _ in range(k): r = jmul(r,a)
    return r

def jinv(a):
    # (A0 + Delta)^-1 = sum (-A0^-1 Delta)^k A0^-1.
    b={0:a[0].inv()}
    d={k:v for k,v in a.items() if k}
    t=jscale(jmul(b,d),-1)
    out=dict(b)
    term={0:sp.eye(a[0].rows)}
    for _ in range(3):
        term=jmul(term,t)
        out=jadd(out,jmul(term,b))
    return out

def jdet(a):
    n=a[0].rows
    out={}
    for p in itertools.permutations(range(n)):
        sign=(-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
        term={0:sp.Matrix([[sign]])}
        for i,j in enumerate(p):
            term=jmul(term,{k:sp.Matrix([[v[i,j]]]) for k,v in a.items()})
        out=jadd(out,term)
    return {k:v[0,0] for k,v in out.items()}

def eqjet(a,b):
    sh=next(iter(a.values())).shape
    return all(a.get(k,sp.zeros(*sh)) == b.get(k,sp.zeros(*sh)) for k in set(a)|set(b))

def rnd(r,c):
    return sp.Matrix(r,c,lambda i,j:rng.randint(-2,2))

def rot(n,i,j,a=sp.Rational(3,5),b=sp.Rational(4,5)):
    R=sp.eye(n);R[i,i]=R[j,j]=a; R[i,j]=-b;R[j,i]=b
    return R

def frames(r,s,m,uniform=False):
    n=r+s+m
    U=sp.eye(n)[:,:r]; V=sp.zeros(n,s)
    for j in range(s):
        if j<r:
            a,b=(sp.Rational(3,5),sp.Rational(4,5)) if uniform or j%2==0 else (sp.Rational(5,13),sp.Rational(12,13))
            V[j,j]=a; V[r+j,j]=b
        else: V[r+j,j]=1
    E=sp.eye(n)[:,r+s:]
    if not uniform:
        R=rot(n,0,n-1)*rot(n,1,n-2,sp.Rational(5,13),sp.Rational(12,13)) if n>3 else rot(n,0,n-1)
        U,V,E=R*U,R*V,R*E
        if r>1: U=U*rot(r,0,r-1)
        if s>1: V=V*rot(s,0,s-1,sp.Rational(5,13),sp.Rational(12,13))
    return U,V,E

# Generic rational frames; verify mixed jets by independent matrix multiplication.
for r,s,m in [(1,1,2),(1,3,2),(2,2,3),(2,3,2),(3,4,2)]:
    for uniform in [False,True]:
        U,V,E=frames(r,s,m,uniform)
        C=U.T*V; I=sp.eye(r); n=U.rows
        W=(sp.eye(n)-V*V.T)*U*(I-C*C.T).inv()
        for ok in [U.T*U==I,V.T*V==sp.eye(s),E.T*E==sp.eye(m),U.T*E==sp.zeros(r,m),V.T*E==sp.zeros(s,m),U.T*W==I,V.T*W==sp.zeros(s,r),E.T*W==sp.zeros(m,r)]:
            check('frame and complement identities',ok)
        for _ in range(8):
            X,Y,Z=rnd(m,r),rnd(m,s),rnd(r,s)
            uj={0:U,1:E*X}; vj={0:V,2:E*Y,4:W*Z}
            check('orthonormal squarefree jets',eqjet(jmul(jt(uj),uj),{0:I}))
            check('orthonormal squarefree jets',eqjet(jmul(jt(vj),vj),{0:sp.eye(s)}))
            cj=jmul(jt(uj),vj)
            check('cross Gram jet',eqjet(cj,{0:C,4:Z,3:X.T*Y}))
            gj=jmul(cj,jt(cj))
            # Compare full frame-jet output with a separate two-direction Hessian jet.
            d={0:C,1:X.T*Y,2:Z}; g=jmul(d,jt(d))
            for k in [1,2,3,4]:
                a=jtrace(jpow(gj,k)).get(7,0)
                b=jtrace(jpow(g,k)).get(3,0)
                check('moment mixed derivative',a==b)
            for sign in [1,-1]:
                a=jadd({0:I},jscale(gj,sign));b=jadd({0:I},jscale(g,sign))
                check('determinant mixed derivative',jdet(a).get(7,0)==jdet(b).get(3,0))
                # Inverse on strict contractions; trace f(h) = 1/(1 +/- h).
                check('rational mixed derivative',jtrace(jinv(a)).get(7,0)==jtrace(jinv(b)).get(3,0))
            check('determinant mixed derivative',jdet(gj).get(7,0)==jdet(g).get(3,0))

# At a uniform cross spectrum, compare derived closed Hessian against
# independent coefficient evaluation for every matrix-unit pair.
for r,s in [(1,1),(1,3),(2,2),(2,3),(3,4)]:
    lam=sp.Rational(3,5); h=lam**2
    C=lam*sp.eye(s)[:r,:]
    units=[]
    for i in range(r):
        for j in range(s):
            M=sp.zeros(r,s); M[i,j]=1; units.append(M)
    for k in [1,2,3]:
        d1=k*h**(k-1); d2=k*(k-1)*h**(k-2)
        M=sp.zeros(r*s,r*s)
        for i,H in enumerate(units):
            for j,K in enumerate(units):
                A=H[:,:r]+H[:,:r].T;B=K[:,:r]+K[:,:r].T
                f=2*d1*sp.trace(H*K.T)+h*d2*sp.trace(A*B)
                D={0:C,1:H,2:K}; G=jmul(D,jt(D))
                check('moment Hessian entries',f==jtrace(jpow(G,k)).get(3,0));M[i,j]=f
        check('nondegenerate moment Hessian',M.det()!=0)
    M=sp.zeros(r*s,r*s)
    for i,H in enumerate(units):
        for j,K in enumerate(units):
            A=H[:,:r]+H[:,:r].T;B=K[:,:r]+K[:,:r].T
            f=h**(r-1)*(2*sp.trace(H*K.T)+4*sp.trace(H[:,:r])*sp.trace(K[:,:r])-sp.trace(A*B))
            D={0:C,1:H,2:K}; G=jmul(D,jt(D))
            check('volume Hessian entries',f==jdet(G).get(3,0));M[i,j]=f
    check('nondegenerate volume Hessian',M.det()!=0)
    if s>=2:
        p=max(1,r//2); inds=[i*s+j for i in range(p) for j in range(p,s)]
        # sqrt(hI+Delta) jet = sqrt(h)I + f' Delta + f''/2 Delta^2.
        d1=1/(2*lam);d2=-1/(4*lam**3)
        M=sp.zeros(len(inds),len(inds))
        for a,i in enumerate(inds):
            for b,j in enumerate(inds):
                H,K=units[i],units[j]; D={0:C,1:H,2:K};G=jmul(D,jt(D));Delta={k:v for k,v in G.items() if k}
                poly=jadd({0:lam*sp.eye(r)},jadd(jscale(Delta,d1),jscale(jmul(Delta,Delta),d2/2)))
                f=2*d1*sp.trace(H*K.T)+h*d2*sp.trace((H[:,:r]+H[:,:r].T)*(K[:,:r]+K[:,:r].T))
                check('square root restricted Hessian',f==jtrace(poly).get(3,0));M[a,b]=f
        check('nondegenerate square root restriction',M.det()!=0)
        check('exceptional padding bound',r<=3*p and s<=2*(s-p))

# Exhaustive signs: independent check of trace estimator mean and variance.
for r,s in [(1,2),(2,3),(3,4),(4,4)]:
    U,V,E=frames(r,s,2)
    C=U.T*V; G=C*C.T
    for k in [1,2,3]:
        A=G**k; q=[]
        for signs in itertools.product([-1,1],repeat=r):
            z=sp.Matrix(signs); val=(z.T*A*z)[0]; q.append(val)
            w=z
            for _ in range(k):w=U.T*(V*(V.T*(U*w)))
            check('matrix-free moments',(z.T*w)[0]==val)
        mu=sum(q)/len(q); var=sum((v-mu)**2 for v in q)/len(q)
        check('trace estimator mean',mu==sp.trace(A))
        check('trace estimator variance',var==2*sum(A[i,j]**2 for i in range(r) for j in range(r) if i!=j))

# Exact rational exponent evaluations and boundary examples.
Q=sp.Rational
def exp(a,b):
    if a==0:return 1+b
    return 1+b+max(0,(1+b)*a-b)**2/(4*a*b)
for a,b,v in [(Q(1,4),Q(1,4),Q(81,64)),(Q(1,2),Q(1,2),Q(25,16)),(Q(3,4),Q(3,4),Q(121,64)),(Q(1,2),Q(1),Q(2)),(Q(3,4),Q(1),Q(25,12)),(Q(1),Q(1),Q(9,4)),(Q(0),Q(1),Q(2))]:
    check('phase-law table',exp(a,b)==v)
for i in range(1,21):
    b=Q(i,20); a=b/(1+b)
    check('phase boundary',exp(a,b)==1+b)
    check('strict excess',exp((a+b)/2,b)>1+b)

print('Exact finite audit; Python/SymPy',sp.__version__)
for group,count in sorted(checks.items()): print(f'{group}: {count} PASS')
print('TOTAL:',sum(checks.values()),'PASS')
print('Scope: finite identities only; no imported asymptotic theorem or smooth-tree theorem is machine-verified.')
