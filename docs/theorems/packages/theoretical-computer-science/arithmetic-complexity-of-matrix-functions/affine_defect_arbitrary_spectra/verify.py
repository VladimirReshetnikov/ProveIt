#!/usr/bin/env python3
"""Exact finite regression tests for paper.tex; not a formal proof."""
from itertools import product
from collections import Counter
from functools import lru_cache
from random import Random
import json
import sys
sys.set_int_max_str_digits(0)
import sympy as s

rng = Random(20261203)
counts = Counter()
def check(flag, name):
    assert bool(flag), name
    counts[name] += 1

def mat(a,b):
    return s.Matrix(a,b,lambda i,j:rng.randint(-4,4))
def skew_set(K,i,j,x):
    K[i,j]=x; K[j,i]=-x

def jet(K,L,M,D):
    return M*D-D*M+(K*L+L*K)*D/2+D*(K*L+L*K)/2-K*D*L-L*D*K

def cancel(K,L,lam,U,V):
    D=s.diag(*lam); C=jet(K,L,s.zeros(len(lam)),D); M=s.zeros(len(lam))
    for u in U:
        for v in V:
            skew_set(M,u,v,-C[u,v]/(lam[v]-lam[u]))
    return M

def slope_line_tests():
    for _ in range(35):
        lam=[-3,-2,-1,0,1,2,3,4]
        g=[3*x+2 for x in lam]
        g[3]+=2;g[4]-=7;g[5]+=1
        U=[0,1];W=[3,4,5];V=[6,7];X=mat(2,3);Y=mat(3,2)
        K=s.zeros(8);L=s.zeros(8)
        for i,u in enumerate(U):
            for j,w in enumerate(W):skew_set(K,u,w,X[i,j]/s.Integer(3*lam[w]+2-g[w]))
        for j,w in enumerate(W):
            for k,v in enumerate(V):skew_set(L,w,v,Y[j,k])
        M=cancel(K,L,lam,U,V)
        check(jet(K,L,M,s.diag(*lam))==s.zeros(8),'different_outer_zero_input')
        check(jet(K,L,M,s.diag(*g)).extract(U,V)==X*Y,'heavy_line_product')

def equal_outer_tests():
    for _ in range(35):
        p,h=2,3;lam=[0,0,0,0,1,2,3,4,5,6];g=[0,0,0,0,1,4,9,16,25,36]
        U=[0,1];V=[2,3];K=s.zeros(10);L=s.zeros(10);X=mat(p,h);Y=mat(h,p)
        for j in range(h):
            b,c=4+2*j,5+2*j
            gamma=-s.Rational(lam[b],lam[c]);eta=-g[b]-gamma*g[c]
            check(eta!=0,'distinct_slope_eta')
            for i,u in enumerate(U):
                skew_set(K,u,b,X[i,j]);skew_set(K,u,c,X[i,j])
            for k,v in enumerate(V):
                skew_set(L,b,v,Y[j,k]/eta);skew_set(L,c,v,gamma*Y[j,k]/eta)
        check(jet(K,L,s.zeros(10),s.diag(*lam))==s.zeros(10),'equal_outer_zero_input')
        check(jet(K,L,s.zeros(10),s.diag(*g)).extract(U,V)==X*Y,'equal_outer_product')

def clone_tests():
    for _ in range(20):
        # Two triples in each pool. Spectral types may repeat within a pool.
        lam=list(range(18));g=[rng.randint(-20,20) for _ in lam]
        triples=[list(range(3*j,3*j+3)) for j in range(6)]
        if _%2==0:
            for j in (1,3,5):
                for k in range(3):lam[3*j+k]=lam[3*(j-1)+k];g[3*j+k]=g[3*(j-1)+k]
        for t in triples:
            if s.Matrix([[1,lam[i],g[i]] for i in t]).det()==0:
                # Entire type gets updated, maintaining table consistency.
                v=lam[t[2]]
                for a,x in enumerate(lam):
                    if x==v:g[a]+=1
        coeff=[]
        for j,t in enumerate(triples):
            base=s.eye(3)[:,j//2]
            rows=s.Matrix([[1,lam[i],g[i]] for i in t]);check(rows.det()!=0,'noncollinear_basis')
            coeff.append(rows.T.inv()*base)
        U=list(range(6));W=list(range(6,12));V=list(range(12,18));K=s.zeros(18);L=s.zeros(18);X=mat(2,2);Y=mat(2,2)
        for u in U:
            for w in W:skew_set(K,u,w,coeff[w//3][w%3]*X[u//3,w//3-2])
        for w in W:
            for v in V:skew_set(L,w,v,Y[w//3-2,v//3-4])
        M=cancel(K,L,lam,U,V);JD=jet(K,L,M,s.diag(*lam));JG=jet(K,L,M,s.diag(*g))
        check(JD==s.zeros(18),'clone_zero_input')
        out=s.zeros(2)
        for i in range(2):
            for k in range(2):
                out[i,k]=sum(coeff[i][u%3]*coeff[4+k][v%3]*(lam[v]-lam[u])*JG[u,v] for u in triples[i] for v in triples[4+k])
        check(out==X*Y,'clone_weighted_product')
        for u,w,v in product(U,W,V):
            c=(s.Rational(lam[v]-lam[w])*g[u]+(lam[w]-lam[u])*g[v])/(lam[v]-lam[u])-g[w]
            check((lam[v]-lam[u])*c==s.Matrix([[1,lam[i],g[i]] for i in [u,w,v]]).det(),'determinant_identity')

@lru_cache(None)
def maxpairs(parts):
    if len(parts)<2:return 0
    best=0
    for i in range(len(parts)):
        for j in range(i+1,len(parts)):
            p=list(parts);p[i]-=1;p[j]-=1
            best=max(best,1+maxpairs(tuple(sorted((x for x in p if x),reverse=True))))
    return best

def partitions(n, cap=None):
    if n==0:yield ();return
    for x in range(min(n,cap or n),1-1,-1):
        for p in partitions(n-x,x):yield (x,)+p

def combinatorial_tests():
    for n in range(1,15):
        for p in partitions(n):check(maxpairs(p)==min(n//2,n-max(p)),'pairing_formula')
    # Exact first and second moments over all type colorings in a small packing.
    triples=[(0,1,2),(0,2,3),(1,3,4),(4,5,6),(0,5,6)]
    m=max(Counter(x for t in triples for x in t).values());t=len(triples);zs=[]
    for coloring in product(range(3),repeat=7):zs.append(sum(all(coloring[x]==0 for x in tri) for tri in triples))
    mean=s.Rational(sum(zs),len(zs));var=s.Rational(sum(z*z for z in zs),len(zs))-mean**2
    check(mean==s.Rational(t,27),'color_mean');check(var<=s.Rational(t*m,9),'color_variance_bound')

def poly_eval(coeff,A,T):
    ans=s.zeros(T.rows,T.cols)
    for c in coeff[::-1]:ans=A*ans+c*T
    return ans

def reflection(n):
    v=mat(n,1)
    if v==s.zeros(n,1):v[0]=1
    return s.eye(n)-2*v*v.T/(v.T*v)[0]

def optimum_line(lam,g):
    types=sorted(set(zip(lam,g)));best=(-1,s.Integer(0),s.Integer(0))
    for i,(x,y) in enumerate(types):
        for z,w in types[i+1:]:
            a=s.Rational(w-y,z-x);b=y-a*x
            weight=sum(a*u+b==v for u,v in zip(lam,g))
            if weight>best[0]:best=(weight,a,b)
    return best

def sketch_tests():
    # P,Q coefficients, ascending order. Spectra include both signs and repeats.
    funcs=[([1],[0,1]),([1,0,1],[-1,1]),([0,0,0,1],[1,0,1]),([0,0,1],[1])]
    for n in [5,7,9]:
        lam=[-4,-3,-2,2,3,4,5,6,7][:n]
        if n==7:lam=[-3,-3,-3,2,2,4,5]
        Q0=reflection(n)*reflection(n);A=Q0*s.diag(*lam)*Q0.T
        for P,Q in funcs:
            g=[s.Rational(sum(c*x**j for j,c in enumerate(P)),sum(c*x**j for j,c in enumerate(Q))) for x in lam]
            weight,a,b=optimum_line(lam,g);d=n-weight
            check(d>0,'positive_defect')
            x=s.Symbol('x');poly=s.Poly(sum(c*x**j for j,c in enumerate(P))-(a*x+b)*sum(c*x**j for j,c in enumerate(Q)),x)
            N=list(reversed(poly.all_coeffs()));S=poly_eval(N,A,s.eye(n));den=poly_eval(Q,A,s.eye(n))
            target=Q0*s.diag(*g)*Q0.T
            check(S.rank()==d,'numerator_rank');check(den.inv()*S==target-a*A-b*s.eye(n),'numerator_identity')
            good=0
            for _ in range(6):
                T=mat(n,d);Z=poly_eval(N,A,T);V=poly_eval(Q,A,Z);B=T.T*V
                if B.det()!=0:
                    good+=1;check(a*A+b*s.eye(n)+Z*B.inv()*Z.T==target,'denominator_aware_sketch')
            check(good>0,'successful_random_sketch')
            T=s.zeros(n,d);check((T.T*poly_eval(Q,A,poly_eval(N,A,T))).det()==0,'reject_singular_sketch')
            # Test the input-height seed on the smallest orbit only; larger
            # seeds would make the exact regression needlessly expensive.
            if n==5:
                u=s.ilcm(*[z.q for z in A]); A0=u*A
                coeff=[c/u**j for j,c in enumerate(N)]
                v=s.ilcm(*[c.q for c in coeff]);N0=[v*c for c in coeff]
                D0=len(N0)-1
                H=2+n+sum(z*z for z in A0)+sum(c*c for c in N0)
                S0=poly_eval(N0,A0,s.eye(n))
                check(S0==v*S,'integer_numerator_identity')
                check(max(abs(z) for z in S0)<=H**(2*D0+2),'integer_height_bound')
                seed=H**(d*(2*D0+d+4)+1)
                T=s.Matrix(n,d,lambda j,i:0 if j<i else s.prod(range(j-i+1,j+1))*seed**(j-i))
                C=s.Matrix.hstack(*S0.columnspace())
                check((C.T*T).det()!=0,'wronskian_success')
                # Prove certificate by testing the same identity with the
                # actual seed on a small diagonal input separately below.
    A=s.diag(-1,0,2);lam=[-1,0,2];d=1;N=[0,-2,1];Q=[1]
    S=poly_eval(N,A,s.eye(3));H=2+3+sum(z*z for z in A)+sum(c*c for c in N)
    seed=H**(d*(2*2+d+4)+1);T=s.Matrix([1,seed,seed**2]);Z=S*T;B=T.T*Z
    check(B.det()!=0,'wronskian_success');check(Z*B.inv()*Z.T==S,'wronskian_recovery')

if __name__=='__main__':
    slope_line_tests();equal_outer_tests();clone_tests();combinatorial_tests();sketch_tests()
    print(json.dumps({'status':'passed','assertions':sum(counts.values()),'checks':dict(sorted(counts.items())),'seed':20261203,'sympy':s.__version__},indent=2))
