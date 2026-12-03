#!/usr/bin/env python3
"""Exact rational checks of the sharp Kronecker rank envelope.

Tests use the catalogued analytic formula as input. They do NOT verify its
proof, or replace the continuous proof in paper.tex. Python standard library.
"""
from fractions import Fraction as F
from itertools import product
from random import Random

ZERO = F(0)
ONE = F(1)

def omega(x):
    a,b,c=sorted(map(F,x),reverse=True)
    if not c:
        return a+b
    return a+b+max(ZERO,(a+b)*c-a*b)**2/(4*a*b*c)

def envelope(L,S):
    L,S=F(L),F(S)
    if L==0:
        assert S==0
        return ZERO
    if S<=L/4:
        return L
    if S<L/2:
        return S+L/2+L*L/(16*S)
    return 3*(L+S)/4

def price_parameter(L,S):
    return ONE if not S else min(ONE,max(F(3,4),F(1,2)+L/(8*S)))

def sum_vectors(xs):
    return tuple(sum(x[j] for x in xs) for j in range(3))

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def D(a):
    return sum(a) - (ONE/sum(ONE/x for x in a) if all(a) else ZERO)

def q_from_arms(a):
    a,b,c=a
    return (a+c,a+b,b+c)

def arms_from_q(q):
    x,y,z=q
    return ((x+y-z)/2,(y+z-x)/2,(z+x-y)/2)

def is_price(q):
    a=arms_from_q(q)
    return min(a)>=0 and D(a)<=1

def optimal_price(x):
    """Exact maximizer for rational x, using the active reciprocal triangle."""
    x=tuple(map(F,x))
    t=omega(x)
    b=(x[0]+x[1],x[1]+x[2],x[2]+x[0])
    if t==max(b):
        a=[ZERO]*3
        a[b.index(t)]=ONE
        q=q_from_arms(a)
    else:
        X,Y,Z=x
        P=X*Y+Y*Z+Z*X
        v=( (Z*(X+Y)-X*Y)/P, (X*(Y+Z)-Y*Z)/P,
            (Y*(Z+X)-Z*X)/P )
        assert min(v)>0 and sum(v)==1
        kap=ONE/(sum(ONE/w for w in v)-1)
        q=q_from_arms(tuple(kap/w for w in v))
    assert is_price(q) and dot(q,x)==t
    return q

def replace_price(q,p):
    r=4*p*(1-p)
    if min(p*x for x in q)>=r:
        return tuple(p*x for x in q)
    j=next(j for j in range(3) if p*q[j]<r)
    return tuple(r if k==j else p for k in range(3))

def construct(profile):
    profile=tuple(map(F,profile))
    i=max(range(len(profile)),key=profile.__getitem__)
    L=profile[i]; S=sum(profile)-L
    if not L:
        return [(ZERO,ZERO,ZERO) for _ in profile]
    if S<=L/2:
        return [(L/2,L/2,ZERO) if j==i else (ZERO,ZERO,l)
                for j,l in enumerate(profile)]
    c=sum(profile)/3
    large=[j for j,l in enumerate(profile) if l>c]
    small=[j for j,l in enumerate(profile) if l<=c]
    assert len(large)<=2
    if len(large)==2:
        order=[large[0]]+small+[large[1]]
    else:
        order=large+small
    pos=ZERO; out=[None]*len(profile)
    for j in order:
        end=pos+profile[j]
        out[j]=tuple(max(ZERO,min(end,(k+1)*c)-max(pos,k*c)) for k in range(3))
        pos=end
    assert pos==3*c
    return out

def test_profile(profile):
    profile=tuple(map(F,profile))
    X=construct(profile)
    L=max(profile); S=sum(profile)-L
    assert [omega(x) for x in X]==list(profile)
    assert all(sum(c>0 for c in x)<=2 for x in X)
    assert omega(sum_vectors(X))==envelope(L,S)
    p=price_parameter(L,S); r=4*p*(1-p)
    assert p*L+r*S==envelope(L,S)
    return 'zero' if not L else ('absorption' if S<=L/4 else 'transition' if S<L/2 else 'balanced')

def check_shape_list(X):
    Ls=[omega(x) for x in X]; i=max(range(len(X)),key=Ls.__getitem__)
    L=Ls[i]; S=sum(Ls)-L; z=sum_vectors(X)
    q=optimal_price(X[i]); p=price_parameter(L,S); r=4*p*(1-p)
    q2=replace_price(q,p)
    assert is_price(q2) and all(b>=p*a and b>=r for a,b in zip(q,q2))
    assert omega(z)>=dot(q2,z)>=p*L+r*S==envelope(L,S)
    assert omega(z)<=L+S
    return omega(z)==envelope(L,S)

def equality_pred(X):
    Ls=[omega(x) for x in X]; i=max(range(len(X)),key=Ls.__getitem__)
    L=Ls[i]; S=sum(Ls)-L; z=sum_vectors(X)
    if not S: return True
    if S>=L/2:
        return len(set(z))==1 and all(sum(c>0 for c in x)<=2 for x in X)
    for j in range(3):
        a,b=[X[i][k] for k in range(3) if k!=j]; c=X[i][j]
        if not all(x[j]==Ls[k] and all(x[t]==0 for t in range(3) if t!=j)
                   for k,x in enumerate(X) if k!=i):
            continue
        if S<=L/4:
            if a>0 and b>0 and a+b==L and c+S<=a*b/(a+b): return True
        else:
            if a==b==L/2 and c==0: return True
    return False

def mm_support(A,B,C):
    return {((i,j),(j,k),(k,i)) for i,j,k in product(range(A),range(B),range(C))}

def check_tensor_product(shape1,shape2):
    A,B,C=shape1; D,E,G=shape2
    X=mm_support(A,B,C); Y=mm_support(D,E,G)
    paired=set()
    for ((i,j),(jj,k),(kk,ii)) in X:
        for ((u,v),(vv,w),(ww,uu)) in Y:
            paired.add(((i*D+u,j*E+v),(jj*E+vv,k*G+w),(kk*G+ww,ii*D+uu)))
    assert paired==mm_support(A*D,B*E,C*G)

if __name__=='__main__':
    rng=Random(20261203)
    counts={k:0 for k in ['zero','absorption','transition','balanced']}
    for m in range(1,6):
        for profile in product(range(7),repeat=m):
            counts[test_profile(profile)]+=1
    for _ in range(4000):
        p=[F(rng.randrange(0,100),rng.randrange(1,35)) for _ in range(rng.randrange(1,13))]
        counts[test_profile(p)]+=1
    print('Sharp construction checks, exact rational profiles:',sum(counts.values()),counts)
    # Independent grid over all pairs of integer log shapes, including boundary.
    shapes=list(product(range(5),repeat=3)); eq=0; n=0
    for x,y in product(shapes,repeat=2):
        X=[tuple(map(F,x)),tuple(map(F,y))]
        is_eq=check_shape_list(X)
        assert is_eq==equality_pred(X)
        eq+=is_eq; n+=1
    print('Exhaustive pair checks (lower bound, upper bound, exact equality):',n,'equalities:',eq)
    for _ in range(2500):
        X=[tuple(F(rng.randrange(0,40),rng.randrange(1,18)) for _ in range(3))
           for _ in range(rng.randrange(1,10))]
        assert check_shape_list(X)==equality_pred(X)
    print('Random rational multi-factor inequality and rigidity checks: 2500')
    prices=0
    for k in range(101):
        p=F(3,4)+F(k,400); r=4*p*(1-p)
        a=(p*(2*p-1),2*p*(1-p),2*p*(1-p))
        assert D(a)==1 and q_from_arms(a)==(p,p,r)
        for _ in range(70):
            a=tuple(F(rng.randrange(0,30),rng.randrange(1,25)) for _ in range(3))
            if D(a): a=tuple(x/D(a)*F(rng.randrange(0,11),10) for x in a)
            # Normalization above can vary by coordinate, which preserves D<=1
            # only by coordinate monotonicity. Use the membership test explicitly.
            q=q_from_arms(a)
            assert is_price(q)
            z=replace_price(q,p)
            assert is_price(z) and all(v>=p*u and v>=r for u,v in zip(q,z))
            prices+=1
    print('Exact curved price identities and replacement checks:',prices)
    tiny=list(product([1,2,3],repeat=3))
    for x,y in product(tiny,repeat=2): check_tensor_product(x,y)
    print('Explicit tensor-support Kronecker isomorphism checks:',len(tiny)**2)
    for x,y,target in [((2,2,0),(0,0,1),F(4)),((2,2,0),(0,0,F(3,2)),F(25,6)),((2,1,0),(0,1,2),F(9,2))]:
        assert omega(sum_vectors([x,y]))==target
    print('All three paper examples: exact.')
    print('PASS. These are finite checks of the new formulas and constructions, not a proof of the catalogued input.')
