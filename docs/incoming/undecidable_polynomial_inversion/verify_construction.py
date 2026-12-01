#!/usr/bin/env python3
"""Executable algebraic transformations from a supplied single-fold polynomial.

No coefficients for a universal single-fold polynomial are assumed or supplied.
The demo P(a,w)=w^2-a has a unique natural witness exactly on squares.
The tests exercise the formulas, not the undecidability theorem.
Only Python's standard library is required.
"""
from fractions import Fraction
from itertools import product
from math import isqrt
from random import Random
from typing import Callable


def pair(s, t):
    return (s+t)**2+s


def unpair(y):
    if y < 0:
        return None
    b = isqrt(y)
    s = y-b*b
    return (s,b-s) if s <= b else None


def pack(w):
    if not w:
        raise ValueError('positive tuple length required')
    return w[0] if len(w)==1 else pair(w[0],pack(w[1:]))


def unpack(y,m):
    if y < 0 or m < 1:
        return None
    if m==1:
        return (y,)
    p=unpair(y)
    if p is None:
        return None
    s,t=p
    rest=unpack(t,m-1)
    return None if rest is None else (s,)+rest


def scalar(P: Callable, a, w):
    E=P(a,*w)**2
    J=pair(E,E*pack(w))
    return pair(J,a)


def invert_scalar_off_squares(P, y, m):
    """Return a natural preimage, None, or 'exceptional' (square target)."""
    if y < 0:
        return None
    if isqrt(y)**2 == y:
        return 'exceptional'
    outer=unpair(y)
    if outer is None:
        return None
    J,a=outer
    inner=unpair(J)
    if inner is None:
        return None
    E,V=inner
    if E<=0 or V%E:
        return None
    w=unpack(V//E,m)
    if w is None or P(a,*w)**2!=E:
        return None
    return (a,*w)


# A sparse polynomial is a sequence of (integer coefficient, exponent tuple).
# Input variable 0 is a; the remaining variables are the original witnesses.
class QuadraticCircuit:
    def __init__(self, terms, m):
        if m<1:
            raise ValueError('at least one witness coordinate is required')
        self.m=m
        self.gates=[]
        for c,exp in terms:
            if len(exp)!=m+1 or any(e<0 for e in exp):
                raise ValueError('bad exponent tuple')
        # Input indices 0,...,m; gate outputs have larger indices.
        def add_gate(op, *args):
            idx=m+1+len(self.gates)
            self.gates.append((op,args))
            return idx
        outs=[]
        for sign in (1,-1):
            acc=add_gate('const',0)
            for c,exp in terms:
                if sign*c<=0:
                    continue
                v=add_gate('const',abs(c))
                for j,e in enumerate(exp):
                    for _ in range(e):
                        v=add_gate('mul',v,j)
                acc=add_gate('add',acc,v)
            outs.append(acc)
        self.outs=tuple(outs)
        self.ell=m+len(self.gates)
        self.h=len(self.gates)+1

    @staticmethod
    def value(gate, vals):
        op,args=gate
        if op=='const': return args[0]
        a,b=(vals[i] for i in args)
        if op=='add': return a+b
        if op=='mul': return a*b
        raise ValueError(op)

    def lift(self,a,w):
        """Unique gate-consistent lift of original natural inputs."""
        vals=[a,*w]
        if len(w)!=self.m:
            raise ValueError('witness length')
        for gate in self.gates:
            vals.append(self.value(gate,vals))
        return tuple(vals[1:])

    def residuals(self,a,z):
        if len(z)!=self.ell:
            raise ValueError('lifted witness length')
        vals=(a,*z)
        r=[vals[self.m+1+j]-self.value(g,vals)
           for j,g in enumerate(self.gates)]
        r.append(vals[self.outs[0]]-vals[self.outs[1]])
        return tuple(r)


def Q(residuals,a,z):
    return sum(q*q for q in residuals(a,z))


def quintic(residuals,a,u,z):
    r=u+Q(residuals,a,z)
    return (a,r,*(r*x for x in z))


def invert_quintic_off_ray(residuals,y):
    """Return natural preimage, None, or 'exceptional' (coordinate ray)."""
    if any(x<0 for x in y): return None
    a,r,*b=y
    if r==0:
        return 'exceptional' if not any(b) else None
    if any(x%r for x in b): return None
    z=tuple(x//r for x in b)
    u=r-Q(residuals,a,z)
    return (a,u,*z) if u>=0 else None


def field_mult(r,x):
    """Coefficient vector of r(theta)*x(theta), theta^k=2."""
    k=len(r)
    assert len(x)==k
    out=[0]*k
    for i,ri in enumerate(r):
        for j,xj in enumerate(x):
            p=i+j
            out[p%k] += ri*xj*(2 if p>=k else 1)
    return tuple(out)


def multiply_blocks(r,x):
    k=len(r)
    assert len(x)%k==0
    return tuple(t for j in range(0,len(x),k)
                 for t in field_mult(r,x[j:j+k]))


def solve_linear(M,b):
    """Exact rational Gauss-Jordan elimination, square nonsingular case."""
    n=len(b)
    A=[[Fraction(x) for x in row]+[Fraction(y)] for row,y in zip(M,b)]
    for i in range(n):
        p=next((j for j in range(i,n) if A[j][i]),None)
        if p is None: raise ValueError('singular')
        A[i],A[p]=A[p],A[i]
        d=A[i][i]
        A[i]=[x/d for x in A[i]]
        for j in range(n):
            if j!=i and A[j][i]:
                d=A[j][i]
                A[j]=[x-d*y for x,y in zip(A[j],A[i])]
    return tuple(row[-1] for row in A)


def invert_blocks(r,b):
    k=len(r)
    assert len(b)%k==0 and any(r)
    cols=[field_mult(r,tuple(int(i==j) for i in range(k))) for j in range(k)]
    M=list(zip(*cols))
    return tuple(x for j in range(0,len(b),k) for x in solve_linear(M,b[j:j+k]))


class Cubic:
    def __init__(self,residuals,ell,h):
        self.residuals=residuals
        self.ell=ell
        self.k=2*h+1
        self.L=self.k*((ell+self.k-1)//self.k)
        self.D=1+self.k+self.L

    def offsets(self,a,x):
        z=x[:self.ell]; v=x[self.ell:]
        q=self.residuals(a,z)
        assert len(q)*2+1==self.k
        return tuple(t for qi in q for t in (qi,-qi))+(sum(y*y for y in v),)

    def forward(self,a,u,x):
        assert len(u)==self.k and len(x)==self.L
        r=tuple(ui+oi for ui,oi in zip(u,self.offsets(a,x)))
        return (a,*r,*multiply_blocks(r,x))

    def invert_off_ray(self,y):
        if len(y)!=self.D or y[0]<0: return None
        a=y[0]; r=y[1:1+self.k]; b=y[1+self.k:]
        if not any(r): return 'exceptional' if not any(b) else None
        x=invert_blocks(r,b)
        if any(t.denominator!=1 or t<0 for t in x): return None
        x=tuple(int(t) for t in x)
        u=tuple(ri-oi for ri,oi in zip(r,self.offsets(a,x)))
        if any(t<0 for t in u): return None
        return (a,*u,*x)


def test():
    rng=Random(242)
    P=lambda a,w:w*w-a
    # Pairing and scalar tests, including arbitrary targets and collisions.
    for a,w in product(range(70),range(40)):
        assert unpair(pair(a,w))==(a,w)
        assert (isqrt(pair(a,w))**2==pair(a,w))==(a==0)
    seen={}
    for a,w in product(range(40),range(40)):
        y=scalar(P,a,(w,))
        assert y not in seen
        seen[y]=(a,w)
        if w*w==a:
            assert y==a*a
            assert invert_scalar_off_squares(P,y,1)=='exceptional'
        else:
            assert isqrt(y)**2!=y
            assert invert_scalar_off_squares(P,y,1)==(a,w)
    for y in range(5000):
        got=invert_scalar_off_squares(P,y,1)
        if got not in (None,'exceptional'):
            assert scalar(P,got[0],got[1:])==y
        elif got is None:
            assert y not in seen
    for _ in range(500):
        x=tuple(rng.randrange(1000) for _ in range(4))
        assert unpack(pack(x),4)==x
    print('PASS: pairing, tuple coding, and 1,600 scalar examples; 5,000 target checks')

    # General circuit compiler for w^2 - a.
    circ=QuadraticCircuit([(1,(0,2)),(-1,(1,0))],1)
    for a,w in product(range(25),range(10)):
        z=circ.lift(a,(w,))
        q=circ.residuals(a,z)
        assert not any(q[:-1]) and q[-1]==P(a,w)
        assert (Q(circ.residuals,a,z)==0)==(w*w==a)
        y=quintic(circ.residuals,a,0,z)
        if w*w==a:
            assert y==(a,0,*([0]*circ.ell))
        else:
            assert invert_quintic_off_ray(circ.residuals,y)==(a,0,*z)
    for _ in range(500):
        a,u=rng.randrange(50),rng.randrange(1,10)
        z=tuple(rng.randrange(30) for _ in range(circ.ell))
        y=quintic(circ.residuals,a,u,z)
        assert invert_quintic_off_ray(circ.residuals,y)==(a,u,*z)
    assert invert_quintic_off_ray(circ.residuals,(2,0,1,*([0]*(circ.ell-1)))) is None
    print(f'PASS: quadratic circuit (ell={circ.ell}, h={circ.h}), 750 quintic examples')

    # A direct quadratic residual for the same demo keeps the field small.
    # Three residual coordinates, padded witness dimension three.
    C=Cubic(lambda a,z:(z[0]**2-a,),ell=1,h=1)
    seen={}
    for a in range(8):
        for u in product(range(3),repeat=C.k):
            for x in product(range(3),repeat=C.L):
                y=C.forward(a,u,x)
                inp=(a,*u,*x)
                assert y not in seen
                seen[y]=inp
                got=C.invert_off_ray(y)
                if got=='exceptional':
                    assert a==x[0]**2 and not any(u) and not any(x[1:])
                else:
                    assert got==inp
    for _ in range(100):
        y=tuple(rng.randrange(-20,21) for _ in range(C.D))
        got=C.invert_off_ray(y)
        if got not in (None,'exceptional'):
            assert C.forward(got[0],got[1:1+C.k],got[1+C.k:])==y
    print(f'PASS: cubic number-field construction, {len(seen):,} distinct outputs, exact rational inverses')
    # Additional test with compiler-generated residuals and larger field.
    big=Cubic(circ.residuals,circ.ell,circ.h)
    a=4; z=circ.lift(a,(2,)); x=z+(0,)*(big.L-len(z))
    assert big.forward(a,(0,)*big.k,x)==(a,0,*([0]*(big.D-2)))
    u=(1,)+(0,)*(big.k-1)
    y=big.forward(a,u,x)
    assert big.invert_off_ray(y)==(a,*u,*x)
    print(f'PASS: compiled cubic example (k={big.k}, D={big.D})')
    print('All finite checks passed. The universal coefficients are not instantiated.')


if __name__=='__main__':
    test()
