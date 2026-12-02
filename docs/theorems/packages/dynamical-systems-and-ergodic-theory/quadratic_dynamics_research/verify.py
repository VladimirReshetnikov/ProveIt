#!/usr/bin/env python3
"""Exact downstream compiler and tests. Requires SymPy. No universal single-fold polynomial is instantiated."""
from fractions import Fraction as F
from itertools import product
import random
import sympy as sp


def add(*ps):
    out = {}
    for p in ps:
        for m, c in p.items():
            out[m] = out.get(m, 0) + c
    return {m:c for m,c in out.items() if c}


def neg(p):
    return {m:-c for m,c in p.items()}


def mul(p, q):
    out = {}
    for a, c in p.items():
        for b, d in q.items():
            m = tuple(sorted(a+b))
            out[m] = out.get(m,0) + c*d
    return {m:c for m,c in out.items() if c}


def var(i):
    return {(i,):1}


def const(c):
    return {():int(c)} if c else {}


def value(p, u):
    ans = 0
    for m,c in p.items():
        t = c
        for i in m:
            t *= u[i]
        ans += t
    return ans


def gradient(p, u):
    g = {}
    for m,c in p.items():
        for j,i in enumerate(m):
            t = c
            for h,k in enumerate(m):
                if h != j:
                    t *= u[k]
            g[i] = g.get(i,0) + t
    return g


class Compiler:
    """Circuit for H(a,z), copying a to one coordinate. Positive/negative sums."""
    def __init__(self, expr, a, z):
        self.z = tuple(z)
        self.aidx = len(z)
        self.d = len(z)+1
        self.gates = []
        self.res = []
        pos, minus = const(0), const(0)
        for powers, coeff in sp.Poly(expr, *z, a).terms():
            coeff = int(coeff)
            term = const(abs(coeff))
            for idx,e in enumerate(powers):
                for _ in range(e):
                    term = self.gate('mul', term, var(idx))
            if coeff > 0:
                pos = self.gate('add', pos, term)
            elif coeff < 0:
                minus = self.gate('add', minus, term)
        self.res.append(add(pos,neg(minus)))
        self.r = len(self.res)+1
        assert self.d >= self.r+1
        assert all(len(m)<=2 for p in self.res for m in p)

    def gate(self, op, x, y):
        # Constant folding is optional; each stored gate is still quadratic.
        result = add(x,y) if op=='add' else mul(x,y)
        if all(len(m)<=1 for m in result) and (len(result)<=1 and
             (not result or next(iter(result))==() or next(iter(result.values()))==1)):
            return result
        idx = self.d
        self.d += 1
        self.gates.append((idx,result))
        self.res.append(add(var(idx),neg(result)))
        return var(idx)

    def equations(self,n):
        return [add(var(self.aidx),const(-n))]+self.res

    def lift(self,n,z):
        u = list(z)+[n]
        for idx,p in self.gates:
            assert idx==len(u)
            u.append(value(p,u))
        return tuple(u)

    def state(self,n,z):
        u=self.lift(n,z)
        assert all(value(p,u)==0 for p in self.equations(n))
        q=u+(0,)*(self.r+1)
        return q+q


def G(P,d,q,symplectic=False):
    r=len(P); u=q[:d]; v=q[d:d+r]; t=q[-1]
    pv=[value(p,u) for p in P]
    if not symplectic:
        return tuple(v)+(t,)+(0,)*(d-r-1)+tuple(pv)+(t*t+sum(x*x for x in v),)
    du=[0]*d
    for p,vi in zip(P,v):
        for i,x in gradient(p,u).items():
            du[i]+=vi*x
    return tuple(du)+tuple(x+2*t*y for x,y in zip(pv,v))+(3*t*t+sum(x*x for x in v),)


def T(P,d,state,symplectic=False,inverse=False):
    D=d+len(P)+1
    x,y=state[:D],state[D:]
    if inverse:
        g=G(P,d,x,symplectic)
        return tuple(2*a-b+c for a,b,c in zip(x,y,g))+tuple(x)
    g=G(P,d,y,symplectic)
    return tuple(y)+tuple(2*b-a+c for a,b,c in zip(x,y,g))


def quartic(a,x,t,z,res,c=2):
    R=(2*t-1)*(3*t-1)
    zero={v:0 for v in x}
    h=sum((q+q.subs(zero)*(R-1))**2 for q in res)+t*(4*t-1)*R
    return sp.expand(h+sum(c*v*v-v for v in z)),sp.expand(h)


def symbolic_small():
    # d=3, r=2. Smooth graph example, P=(A-n,b^2-c).
    n=sp.Symbol('n'); d=3;r=2;D=d+r+1
    q=sp.symbols('q:6'); u=q[:d]; v=q[d:d+r];t=q[-1]
    P=sp.Matrix([u[0]-n,u[1]**2-u[2]])
    phi=sum(v[i]*P[i] for i in range(r))+t*sum(x*x for x in v)+t**3
    g0=sp.Matrix([*v,t,*P,t*t+sum(x*x for x in v)])
    g1=sp.Matrix([sp.diff(phi,x) for x in q])
    I=sp.eye(D); O=sp.zeros(D); J=O.row_join(I).col_join((-I).row_join(O))
    for g in (g0,g1):
        M=O.row_join(I).col_join((-I).row_join(2*I+g.jacobian(q)))
        assert sp.expand(M.det())==1
        assert all(sp.Poly(p,*q,n).total_degree()<=2 for p in g)
        delta=g-g.subs(n,0)
        assert list(delta)==[0]*d+[-n,0,0]
    assert (M.T*J*M-J).applyfunc(sp.expand)==sp.zeros(2*D)
    print('Symbolic toy: determinant 1, degree <= 2, one-translation form, symplectic identity verified.')


def fixtures():
    a,b,t=sp.symbols('a b t'); z=sp.symbols('z:4'); s=sp.symbols('s:4')
    rng=random.Random(26012026)
    for signed in (False,True):
        x=(b,)+s if signed else (b,)
        res=[b*b-(2*a+1)]
        if signed: res.append(b-sum(i*i for i in s))
        H,h=quartic(a,x,t,z,res)
        C=Compiler(H,a,x+(t,)+z)
        print(f'{"Signed" if signed else "Nonnegative"} fixture: {C.d} graph coordinates, {C.r} equations, {2*(C.d+C.r+1)} map coordinates.')
        for n in (0,1,4):
            P=C.equations(n)
            # Exact rational local sections: all original x zero, t=1/2 or 1/3.
            for den in (2,3):
                zz=(0,)*len(x)+(F(1,den),)+(0,)*4
                assert H.subs(dict(zip((a,)+x+(t,)+z,(n,)+zz)))==0
                state=C.state(n,zz)
                for symp in (False,True):
                    assert T(P,C.d,state,symp)==state
                for prime in (2,3,5,7,11):
                    if prime==den: continue
                    residue=tuple(int(F(v).numerator*pow(F(v).denominator,-1,prime)%prime) for v in state)
                    for symp in (False,True):
                        assert tuple(v%prime for v in T(P,C.d,residue,symp))==residue
            # Integer source witnesses: b^2 = 2n+1 with b>=0.
            matches=[b0 for b0 in range(5) if b0*b0==2*n+1]
            count=0
            for b0 in matches:
                reps=([q for q in product(range(-2,3),repeat=4) if sum(i*i for i in q)==b0] if signed else [()])
                for rep in reps:
                    zz=(b0,)+tuple(rep)+(0,)*5
                    assert H.subs(dict(zip((a,)+x+(t,)+z,(n,)+zz)))==0
                    state=C.state(n,zz)
                    if not signed: assert min(state)>=0
                    for symp in (False,True):
                        assert T(P,C.d,state,symp)==state
                    count+=1
            assert count==({0:8,1:0,4:32}[n] if signed else {0:1,1:0,4:1}[n])
            # Exact inverse, reversibility, one-coordinate translation, drift identity.
            D=C.d+C.r+1
            for symp in (False,True):
                for scale in (1,3):
                    state=tuple(F(rng.randrange(-2,3),scale) for _ in range(2*D))
                    nxt=T(P,C.d,state,symp)
                    assert T(P,C.d,nxt,symp,True)==state
                    assert T(P,C.d,T(P,C.d,state,symp,True),symp)==state
                    rev=lambda w:w[D:]+w[:D]
                    assert rev(T(P,C.d,rev(state),symp))==T(P,C.d,state,symp,True)
                    base=T(C.equations(0),C.d,state,symp)
                    assert tuple(x-y for x,y in zip(nxt,base))==tuple(-n if j==D+C.d else 0 for j in range(2*D))
                    q=state[D:]; v=q[C.d:C.d+C.r]; tt=q[-1]
                    assert nxt[-1]-2*state[-1]+state[D-1]==(3 if symp else 1)*tt*tt+sum(i*i for i in v)
            print(f'  n={n}: {count} lifted integer witness(es); local sections, modular reductions, exact map/inverse/translation checked.')
        # Small unsigned fixture: exact critical-value certificate at a sample n.
        if not signed:
            for n in (0,1,4):
                hn=h.subs(a,n)
                basis=sp.groebner([sp.diff(hn,b),sp.diff(hn,t),2*hn-1],b,t,domain=sp.QQ)
                assert list(basis)==[1],f'fixture singular at {n}'
            print('  Unsigned fixture: exact unit ideal for c=2 at n=0,1,4.')

if __name__=='__main__':
    symbolic_small()
    fixtures()
    print('All downstream fixture tests passed. No universal source polynomial or Lean proof is instantiated.')
