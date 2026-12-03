#!/usr/bin/env python3
"""Finite exact checks for the random-mask compiler; no third-party packages."""
from fractions import Fraction as F
from itertools import permutations, product
from collections import defaultdict
from math import prod
import json
import random


def mm(A,B):
    return [[sum((x*y for x,y in zip(row,col)),0) for col in zip(*B)] for row in A]


def ident(n):
    return [[F(i==j) for j in range(n)] for i in range(n)]


def inverse(A):
    n=len(A)
    if not n:return []
    B=[list(map(F,row))+eye for row,eye in zip(A,ident(n))]
    for j in range(n):
        i=next(i for i in range(j,n) if B[i][j])
        B[j],B[i]=B[i],B[j]
        x=B[j][j]; B[j]=[v/x for v in B[j]]
        for i in range(n):
            if i!=j:
                x=B[i][j]
                if x:B[i]=[a-x*b for a,b in zip(B[i],B[j])]
    return [row[n:] for row in B]


def power(A,n):
    R=ident(len(A))
    for _ in range(n): R=mm(R,A)
    return R


def sub(A,S):return [[A[i][j] for j in S] for i in S]


def masks(n,p,root=0):
    other=[i for i in range(n) if i!=root]
    for bits in product((0,1),repeat=len(other)):
        S=[root]+[i for i,b in zip(other,bits) if b]
        yield S,p**sum(bits)*(1-p)**(len(other)-sum(bits))


def add_edge(G,i,j,w=1):
    assert i!=j and j not in G[i]
    G[i][j]=w;G[j][i]=w


def directed_gadget(n,arcs):
    G=[{} for _ in range(4*n)]
    for i in range(n):
        for j in range(3):add_edge(G,4*i+j,4*i+j+1)
    for (i,j),w in arcs.items():
        if i!=j:add_edge(G,4*i+3,4*j,w)
    return G,1


def directed_hc(n,arcs):
    return sum(prod(arcs.get((i,j),0) for i,j in zip((0,)+perm,perm+(0,)))
               for perm in permutations(range(1,n)))


def rooted_hc(G,r):
    n=len(G)
    def dfs(v,seen,weight):
        if len(seen)==n:return weight*G[v].get(r,0)
        return sum(dfs(w,seen|{w},weight*a) for w,a in G[v].items() if w not in seen)
    return dfs(r,{r},1)


def check_bipartite(G):
    colors={}
    for v in range(len(G)):
        if v in colors:continue
        colors[v]=0;stack=[v]
        while stack:
            x=stack.pop()
            for y in G[x]:
                if y in colors:assert colors[y]!=colors[x]
                else:colors[y]=1-colors[x];stack.append(y)
    return True


def build_compiler(G,r,K):
    """Indices: root=0, leaf=1; all remaining nodes in blocks of K."""
    H=[{} for _ in range(2+(len(G)-1)*K)]
    groups={};ports={};q=2
    for v in range(len(G)):
        if v==r:continue
        group=list(range(q,q+K));q+=K;groups[v]=group
        for x,y in zip(group,group[1:]):add_edge(H,x,y)
        slots=[group[0],group[0],group[2],group[4]]
        assert len(G[v])<=len(slots)
        for w,j in zip(sorted(G[v]),slots):ports[v,w]=j
    for v in range(len(G)):
        for w,a in G[v].items():
            if v<w:add_edge(H,0 if v==r else ports[v,w],0 if w==r else ports[w,v],a)
    add_edge(H,0,1)
    assert len(H[1])==1 and max(map(len,H))<=3
    assert check_bipartite(H)
    return H


def check_graphs():
    rng=random.Random(20261202);cases=0
    for n in (3,4,5,6):
        for _ in range(8):
            arcs={}
            # Three cyclic shift matchings ensure bounded in/out degree.
            shifts=rng.sample(range(1,n),min(3,n-1))
            for d in shifts:
                for i in range(n):
                    if rng.random()<.8:arcs[i,(i+d)%n]=rng.randint(1,9)
            G,r=directed_gadget(n,arcs)
            assert max(map(len,G))<=4 and check_bipartite(G)
            assert rooted_hc(G,r)==2*directed_hc(n,arcs)
            H=build_compiler(G,r,len(G)+4)
            assert len(H)==2+(4*n-1)*(4*n+4)
            cases+=1
    return cases


def mask_limit_check():
    # Base graph triangle; two length-3 active groups. The algebra works on
    # arbitrary base graphs, even though the main construction is bipartite.
    k=3; p=F(1,2); A=[[0,2,3],[2,0,5],[3,5,0]]
    # B lifts each base edge once; root 0, groups 1..3 and 4..6.
    B=[[0]*7 for _ in range(7)]
    for i,j,w in [(0,1,2),(0,5,3),(3,4,5)]:B[i][j]=B[j][i]=w
    moments=[0]*7
    for S,prob in masks(7,p):
        T=[0]+[j for j,g in enumerate((list(range(1,4)),list(range(4,7))),1) if set(g)<=set(S)]
        U=[[int((v==0 and c==0) or (c>0 and v in range(3*c-2,3*c+1))) for c in T] for v in S]
        R=mm(U,list(zip(*U)))
        BS=sub(B,S); RB=mm(BS,R)
        for j in (2,3,4,5,6):
            lhs=mm(R,power(RB,j))[0][0]
            rhs=power(sub(A,T),j)[0][0]
            assert lhs==rhs
            moments[j]+=prob*lhs
    for j in (2,3,4,5,6):
        rhs=sum(prob*power(sub(A,T),j)[0][0] for T,prob in masks(3,p**k))
        assert moments[j]==rhs
    return {'mask_count':64,'orders':[2,3,4,5,6],'moments':{str(j):str(moments[j]) for j in range(2,7)}}


def pmul(a,b):
    out=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    while len(out)>1 and out[-1]==0:out.pop()
    return out


def psub(a,b):
    out=[(a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
    while len(out)>1 and out[-1]==0:out.pop()
    return out


def detpoly(diag):
    # det(I+u M), where M tridiagonal with given diagonal and offdiag -1.
    a=[F(1)];b=[F(1),F(diag[0])]
    for d in diag[1:]:a,b=b,psub(pmul([1,d],b),pmul([0,0,1],a))
    return b


def path_diag(k):return [1]+[2]*(k-2)+[1]


def denominator_poly(k):
    P=detpoly(path_diag(k))
    for j in range(1,k+1):
        P=pmul(P,detpoly([2]*j));P=pmul(P,detpoly([1]+[2]*(j-1)))
    assert len(P)-1==k*k+2*k-1
    return P


def peval(P,u):
    ans=F(0)
    for c in reversed(P):ans=ans*u+c
    return ans


def leading_interpolate(xs,ys):
    return sum(y/prod(x-z for j,z in enumerate(xs) if i!=j) for i,(x,y) in enumerate(zip(xs,ys)))


def port_distribution(k,a,p):
    # Exact probabilities for contiguous retained interval containing port a.
    out=defaultdict(F)
    for bits in product((0,1),repeat=k):
        if not bits[a]:continue
        left=right=a
        while left>0 and bits[left-1]:left-=1
        while right+1<k and bits[right+1]:right+=1
        out[left,right]+=p**sum(bits)*(1-p)**(k-sum(bits))
    return out


def detval(diag,u):
    if not diag:return F(1)
    a,b=F(1),1+u*diag[0]
    for d in diag[1:]:a,b=b,(1+u*d)*b-u*u*a
    return b


def port_moment(k,a,p,u,q,distribution):
    diag=path_diag(k);total=F(0)
    for (l,r),prob in distribution.items():
        # Coefficient in the root inverse for the two-base-vertex test,
        # at order 2q; lifted edge weight 1.
        R=k*detval(diag[l:a],u)*detval(diag[a+1:r+1],u)/detval(diag[l:r+1],u)
        total+=prob*R**q
    return total


def check_interpolation():
    results=[]
    for k,q in [(2,1),(3,2),(5,1)]:
        a=k//2;p=F(1,2);P=denominator_poly(k);N=2*q;d=(N+1)*(len(P)-1)
        xs=[F(i+1,8*(d+2)) for i in range(d+1)]
        dist=port_distribution(k,a,p)
        ys=[peval(P,u)**(N+1)*port_moment(k,a,p,u,q,dist) for u in xs]
        recovered=leading_interpolate(xs,ys)/P[-1]**(N+1)
        assert recovered==p**k
        results.append({'k':k,'order':N,'points':d+1,'recovered':str(recovered)})
    # Independent interpolation in q: recover top coefficient of polynomial.
    W=[F(7),F(3),F(11),F(19),F(2)]
    xs=[F(1,2)**k for k in range(5,10)]
    assert leading_interpolate(xs,[peval(W,x) for x in xs])==W[-1]
    return results


def check_leaf():
    count=0
    # Exact rational Schur complement on all masks, for a small precision.
    A=[[F(1),F(-1,7),0],[F(-1,7),F(1),F(-1,8)],[0,F(-1,8),F(1)]]
    for y in [F(1,9),F(1,20),F(0)]:
        for S,_ in masks(3,F(1,2)):
            M=sub(A,S);a=inverse(M)[0][0]
            T=[[F(1)]+[-y]+[F(0)]*(len(M)-1)]
            T += [[-y if i==0 else F(0)]+row for i,row in enumerate(M)]
            assert inverse(T)[0][0]==1/(1-y*y*a)
            count+=1
    return count


def walk_sums(G,r,p,ell):
    V=[F(0)]*(ell+1);L=V.copy()
    def visit(v,j,weight,seen,m):
        if j and v==r:
            val=weight*p**len(seen-{r});V[j]+=val;L[j]+=val/m
        if j==ell:return
        for w,a in G[v].items():visit(w,j+1,weight*a,seen|{w},m+(v==r))
    visit(r,0,F(1),{r},0)
    return V,L


def check_walk_expansion():
    G=[{} for _ in range(4)]
    for i,j,w in [(0,1,F(1,9)),(1,2,F(1,10)),(2,3,F(1,11)),(3,0,F(1,12)),(1,3,F(1,13))]:add_edge(G,i,j,w)
    A=[[G[i].get(j,F(0)) for j in range(4)] for i in range(4)]
    p=F(2,3);ell=8;V,L=walk_sums(G,0,p,ell)
    for j in range(1,ell+1):
        vr=lr=F(0)
        for S,prob in masks(4,p):
            T=S[1:];U=power(sub(A,S),j);W=power(sub(A,T),j)
            vr+=prob*U[0][0];lr+=prob*(sum(U[i][i] for i in range(len(U)))-sum(W[i][i] for i in range(len(W))))/j
        assert V[j]==vr and L[j]==lr
    delta=F(1,3);exact=F(0)
    for S,prob in masks(4,p):
        B=sub(A,S);Q=[[F(i==j)-B[i][j] for j in range(len(S))] for i in range(len(S))]
        exact+=prob*(inverse(Q)[0][0]-1)
    trunc=sum(V);tail=V[2]*delta**(ell-1)/(1-delta)
    assert 0<=exact-trunc<=tail
    assert V[2]==L[2]
    return {'max_order':ell,'variance_tail_bound_passed':True,'variance_excess':str(exact),'variance_truncation':str(trunc)}


if __name__=='__main__':
    out={'directed_hamiltonian_and_graph_cases':check_graphs(),
         'all_or_none_limit':mask_limit_check(),
         'small_parameter_interpolation':check_interpolation(),
         'leaf_schur_complement_cases':check_leaf(),
         'rooted_walk_and_trace_checks':check_walk_expansion(),
         'status':'all finite exact checks passed',
         'scope':'Finite identities only; not a proof of the imported lower bound or formal verification of the asymptotic theorem.'}
    print(json.dumps(out,indent=2))
