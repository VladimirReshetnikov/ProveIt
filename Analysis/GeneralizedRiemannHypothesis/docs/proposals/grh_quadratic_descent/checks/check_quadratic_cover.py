#!/usr/bin/env python3
"""Exact finite tests of the quadratic-algebra replacement. Run with Python 3."""
from itertools import product
from math import gcd
from collections import Counter
import json

# F4 = F2[a]/(a^2+a+1), represented by two bits.
def mul4(x,y):
    v = (x if y & 1 else 0) ^ ((x << 1) if y & 2 else 0)
    return v ^ (7 if v & 4 else 0)

def bar4(x):
    return mul4(x,x)

def add(a,b):
    return tuple(x ^ y for x,y in zip(a,b))

def scale(a, s):
    return tuple(mul4(x,s) for x in a)

# Monic quadratic quotient T^2 = t1*T+t0, with two F4 coefficients.
def quadratic(a,b,t0,t1):
    c=mul4(a[1],b[1])
    return (mul4(a[0],b[0]) ^ mul4(c,t0),
            mul4(a[0],b[1]) ^ mul4(a[1],b[0]) ^ mul4(c,t1))

def mm4(a,b):
    return tuple(mul4(a[2*i],b[j]) ^ mul4(a[2*i+1],b[2+j])
                 for i in range(2) for j in range(2))

def adj4(a):
    return tuple(bar4(v) for v in (a[0],a[2],a[1],a[3]))

identity=(1,0,0,1)
zero=(0,0,0,0)

def matrix_eval(q,b):
    return add(scale(identity,q[0]),scale(b,q[1]))

def swapped_norm_check(prod,one,g,ginv,h,hinv):
    # Work over A x A with tau swapping the factors. Choose the lifted
    # unit as (g*h,h^-1) so both components participate in the norm.
    # In characteristic two with m=1, the wanted witness has form 1+z.
    both=lambda a,b: tuple(prod(x,y) for x,y in zip(a,b))
    one_pair=(one,one)
    v=(prod(g,h),hinv)
    v_inv=(prod(hinv,ginv),h)
    z=tuple(add(a,one) for a in v); zinv=tuple(add(a,one) for a in v_inv)
    vp=tuple(add(a,one) for a in z)
    vp_inv=tuple(add(a,one) for a in zinv)
    assert both(vp,vp_inv)==one_pair
    assert both(vp,vp[::-1])==(g,g)
    assert vp!=vp[::-1]
    return dict(z=z,z_inverse=zinv,norm=(g,g))

def unitary_char_two():
    # A = F4[x]/((x+a)^2), B0=F4[S]/((S+1)^2).
    # C=B0[X]/(X^2-S*X-S), with its semilinear involution.
    # In A, s0=x^2/(1+x) satisfies (s0+1)^2=0.
    def amul(v,w): return quadratic(v,w,3,0)
    def bmul(v,w): return quadratic(v,w,1,0)
    bzero=(0,0)
    bone=(1,0)
    s=(0,1)
    def cmul(v,w):
        ac=bmul(v[:2],w[:2]); bd=bmul(v[2:],w[2:])
        return add(ac,bmul(s,bd))+add(add(bmul(v[:2],w[2:]),bmul(v[2:],w[:2])),bmul(s,bd))
    def rho(v):
        a=tuple(map(bar4,v[:2])); b=tuple(map(bar4,v[2:]))
        return add(a,bmul(s,b))+b
    x=bzero+bone
    one=bone+bzero
    u=add(one,x)
    assert cmul(u,rho(u))==one
    elems=list(product(range(4),repeat=4))
    for v in elems:
        assert rho(rho(v))==v
        assert all(rho(cmul(v,w))==cmul(rho(v),rho(w)) for w in elems)
    def unit_inverse(v):
        return next((w for w in elems if cmul(v,w)==one),None)
    witnesses=[(v,unit_inverse(v)) for v in elems if cmul(u,rho(v))==v]
    witnesses=[(v,w) for v,w in witnesses if w is not None]
    g,ginv=witnesses[0]
    xu=(0,1)
    ainv=next(v for v in product(range(4),repeat=2) if amul(add(bone,xu),v)==bone)
    s0=amul(amul(xu,xu),ainv)
    assert amul(add(s0,bone),add(s0,bone))==bzero
    def down(v):
        return add(add((v[0],0),scale(s0,v[1])),amul(xu,add((v[2],0),scale(s0,v[3]))))
    for v in elems:
        for w in elems:
            assert down(cmul(v,w))==amul(down(v),down(w))
    gpoly,invpoly=down(g),down(ginv)
    nroots,polar,non_scalar=0,0,0
    for b in product(range(4),repeat=4):
        if mm4(b,b)!=scale(identity,3): continue
        nroots+=1
        T=matrix_eval(gpoly,b)
        assert mm4(T,matrix_eval(invpoly,b))==identity
        if mm4(adj4(b),add(identity,b))!=b: continue
        polar+=1
        non_scalar+=int(b[1]!=0 or b[2]!=0 or b[0]!=b[3])
        assert mm4(add(identity,b),adj4(T))==T
    explicit_tau=swapped_norm_check(amul,bone,gpoly,invpoly,add(bone,xu),ainv)
    # For nontrivial tau use C x C, swap its two factors, and lift (g,g)
    # as the norm of (g,1). This tau commutes with componentwise rho.
    assert (cmul(g,one),cmul(one,g))==(g,g)
    assert (cmul(g,ginv),cmul(one,one))==(one,one)
    assert nroots>polar>non_scalar>0
    return dict(cover_elements=len(elems),multiplicative_pairs=len(elems)**2,
                ring_map_pairs=len(elems)**2,unit_coboundaries=len(witnesses),
                polynomial_g=list(gpoly),polynomial_inverse=list(invpoly),swapped_tau=explicit_tau,
                matrix_roots=nroots,compatible_roots=polar,nonscalar_compatible_roots=non_scalar)

def hermitian_char_two():
    # A=F4[x]/(x^2) with coefficientwise conjugation.
    def prod(v,w): return quadratic(v,w,0,0)
    U=(1,1); x=(0,1)
    for y in product(range(4),repeat=2):
        g=add((1,0),prod(x,y))
        if prod(prod(g,U),tuple(map(bar4,g)))==(1,0): break
    else: raise AssertionError("no relative norm witness")
    num=0
    for b in product(range(4),repeat=4):
        if mm4(b,b)!=zero or adj4(b)!=b: continue
        num+=1
        T=matrix_eval(g,b)
        assert mm4(mm4(T,add(identity,b)),adj4(T))==identity
        assert T==add(identity,mm4(b,matrix_eval(y,b)))
    assert num>1
    ginv=next(v for v in product(range(4),repeat=2) if prod(v,g)==(1,0))
    explicit_tau=swapped_norm_check(prod,(1,0),g,ginv,U,U)
    return dict(polynomial_g=list(g),compatible_matrices=num,swapped_tau=explicit_tau)

def modular_matrices(n,m):
    # Split involution (A,D)^*=(transpose D,transpose A) over (Z/n)^2.
    # No division by m occurs; m ranges over zero divisors including 0.
    eye=(1,0,0,1)
    def plus(a,b): return tuple((x+y)%n for x,y in zip(a,b))
    def times(a,c): return tuple(x*c%n for x in a)
    def mm(a,b): return tuple((a[2*i]*b[j]+a[2*i+1]*b[2+j])%n for i in range(2) for j in range(2))
    def tr(a): return a[0],a[2],a[1],a[3]
    outputs=Counter()
    for a in product(range(n),repeat=4):
        u=plus(eye,times(a,m))
        det=(u[0]*u[3]-u[1]*u[2])%n
        if gcd(det,n)!=1:
            outputs['excluded_nonunit_u']+=1
            continue
        inv=times((u[3],-u[1],-u[2],u[0]),pow(det,-1,n))
        s=mm(mm(a,a),inv)
        astar=times(mm(a,inv),-1)
        assert astar==plus(times(s,m),times(a,-1))
        assert mm(u,plus(eye,times(astar,m)))==eye
        assert mm(a,a)==plus(times(mm(s,a),m),s)
        assert mm(a,astar)==times(s,-1)
        # Canonical g=(u,I) on split coefficients. Relative at m even
        # when m is a zero divisor and for nonsymmetric matrices.
        b=tr(astar)
        v=plus(eye,times(b,m))
        assert mm(v,tr(u))==eye
        assert tr(s)==mm(mm(b,b),tr(u))
        # Both branches are also tested with a second independent copy of
        # the split coefficient ring, on which tau interchanges the copies.
        # In pair notation h=(u,I), hinv=(u^-1,I). The corrected units
        # are (u,I) for k=1 and (u^-1,I) for k=0.
        pm=lambda v,w: (mm(v[0],w[0]),mm(v[1],w[1]))
        one=(eye,eye); h=(u,eye); hinv=(inv,eye)
        # g_0 * U_herm * g_0^star = 1 for Y_herm=(a,a^t).
        g0=hinv
        assert pm(pm(g0,(u,tr(u))),(eye,tr(inv)))==one
        # g0-1 = mY*(-u^-1,0), including m=0, without division.
        assert plus(eye,times(mm(a,times(inv,-1)),m))==inv
        for g,gi in ((h,hinv),(hinv,h)):
            lift=(pm(g,h),hinv); lift_inv=(pm(hinv,gi),h)
            assert (pm(lift[0],lift_inv[0]),pm(lift[1],lift_inv[1]))==(one,one)
            assert (pm(lift[0],lift[1]),pm(lift[1],lift[0]))==(g,g)
            # Existence of a matrix Z with V=I+mZ over Z/n is exactly
            # entrywise divisibility of V-I by gcd(m,n).
            d=gcd(m,n)
            for pair in lift+lift_inv:
                for mat in pair:
                    assert all((x-y)%d==0 for x,y in zip(mat,eye))
        outputs['invertible_u']+=1
        outputs['nonsymmetric_a']+=int(a!=tr(a))
    return dict(outputs)

def orbit_packet_char_two():
    # O=F4 x F4, tau interchanges the factors, bar is coefficientwise
    # Frobenius. The input q=(q1,q2) is NOT tau-fixed. The monic orbit
    # product is diagonal, with q1=(X+a)^2, q2=(X+a^2)^2.
    def mulpoly(p,q):
        out=[0]*(len(p)+len(q)-1)
        for i,a in enumerate(p):
            for j,b in enumerate(q): out[i+j]^=mul4(a,b)
        return tuple(out)
    def rem(p,q):
        z=list(p)
        assert q[-1]==1
        while len(z)>=len(q):
            i=len(z)-len(q)
            c=z[-1]
            for j,b in enumerate(q):z[i+j]^=mul4(c,b)
            z.pop()
        return tuple(z+[0]*(len(q)-1-len(z)))
    def evmat(p,b):
        out=zero
        for coeff in reversed(p):out=add(mm4(out,b),scale(identity,coeff))
        return out
    q1=(3,0,1); q2=(2,0,1)
    q=mulpoly(q1,q2)
    assert (q1,q2)!=(q2,q1)
    assert q==mulpoly(q2,q1)
    # Combined witness CRT-interpolates the two valid degree-one solutions
    # 1+aX and 1+a^2X. Uniqueness is only used to compute this example.
    els=list(product(range(4),repeat=4))
    g=next(v for v in els if rem(v,q1)==(1,2) and rem(v,q2)==(1,3))
    prodA=lambda a,b: rem(mulpoly(a,b),q)
    one=(1,0,0,0); u=(1,1,0,0)
    inv=lambda a:next(v for v in els if prodA(a,v)==one)
    gi=inv(g)
    lifts=swapped_norm_check(prodA,one,g,gi,u,inv(u))
    nroots=compatible=mixed=mixed_compatible=0
    for b in product(range(4),repeat=4):
        if evmat(q,b)!=zero:continue
        nroots+=1;is_mixed=evmat(q1,b)!=zero and evmat(q2,b)!=zero
        mixed+=int(is_mixed)
        T=evmat(g,b)
        assert mm4(T,evmat(gi,b))==identity
        if mm4(adj4(b),add(identity,b))!=b:continue
        compatible+=1;mixed_compatible+=int(is_mixed)
        assert mm4(add(identity,b),adj4(T))==T
    assert mixed_compatible>0
    return dict(orbit_product=q,common_g=g,swapped_tau=lifts,all_roots=nroots,
                mixed_roots=mixed,compatible=compatible,mixed_compatible=mixed_compatible)

def f25_missing_source():
    # F25=F5[h]/(h^2-2); h^5=-h. No source matrix having
    # q=(x-1)(x-3) can meet the star law (det(1+Y) has wrong norm).
    def mul(a,b):
        return ((a[0]*b[0]+2*a[1]*b[1])%5,(a[0]*b[1]+a[1]*b[0])%5)
    def plus(a,b):
        return ((a[0]+b[0])%5,(a[1]+b[1])%5)
    bar=lambda a:(a[0],-a[1]%5)
    qdet=(2*4)%5
    assert qdet==3 and qdet*qdet%5!=1
    h=(0,1); one=(1,0)
    # g(X)=1+((X-1)/2)(h-1). Interpolation supplies a single unit at both roots.
    roots=[]
    for b in (1,3):
        g=plus(one,mul(((b-1)*3%5,0),plus(h,(4,0))))
        assert g!=(0,0)
        compatible=(b*(1+b)+b)%5==0
        if compatible: assert mul((1+b,0),bar(g))==g
        roots.append(dict(B=b,g=g,star_compatible=compatible))
    assert roots[1]['g']==h
    return dict(determinant_1_plus_Y=qdet,determinant_norm=qdet*qdet%5,roots=roots)

if __name__=='__main__':
    result={'strictness_F25':f25_missing_source(),'orbit_packet_F4':orbit_packet_char_two(),'unitary_F4':unitary_char_two(),'hermitian_F4':hermitian_char_two(),
            'modular':{f'n={n},m={m}':modular_matrices(n,m)
                       for n,m in [(2,0),(4,2),(4,3),(6,2),(6,3),(8,4),(9,3)]}}
    print(json.dumps(result,indent=2))
