#!/usr/bin/env python3
"""Finite exact checks over F_p. No external dependencies; not an asymptotic proof."""
from itertools import combinations, product
from random import Random
from collections import deque
P=1000003
RNG=Random(20261203)

def det(a):
    a=[list(map(lambda x:x%P,row)) for row in a]; n=len(a); out=1
    for i in range(n):
        j=next((j for j in range(i,n) if a[j][i]),None)
        if j is None:return 0
        if i!=j:a[i],a[j]=a[j],a[i];out=-out
        v=a[i][i];out=out*v%P; inv=pow(v,-1,P)
        for j in range(i+1,n):
            if not a[j][i]:continue
            q=a[j][i]*inv%P; row=a[j]; src=a[i]
            for k in range(i+1,n):row[k]=(row[k]-q*src[k])%P
            row[i]=0
    return out%P

def inv(a):
    n=len(a); a=[[x%P for x in row]+[int(i==j) for j in range(n)] for i,row in enumerate(a)]
    for i in range(n):
        j=next(j for j in range(i,n) if a[j][i]);a[i],a[j]=a[j],a[i]
        q=pow(a[i][i],-1,P);a[i]=[x*q%P for x in a[i]]
        for j in range(n):
            if j!=i:
                q=a[j][i];a[j]=[(x-q*y)%P for x,y in zip(a[j],a[i])]
    return [row[n:] for row in a]

def mm(a,b):
    bt=list(zip(*b));return [[sum(x*y for x,y in zip(row,col))%P for col in bt] for row in a]
def mv(a,b):return [sum(x*y for x,y in zip(row,b))%P for row in a]
def tr(a):return list(map(list,zip(*a)))
def eye(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def lap(n,edges,c):
    a=[[0]*n for _ in range(n)]
    for (u,v),w in zip(edges,c):
        a[u][u]+=w;a[v][v]+=w;a[u][v]-=w;a[v][u]-=w
    return [[x%P for x in row] for row in a]
def tau(n,edges,c,root=0):
    a=lap(n,edges,c);return det([[x for j,x in enumerate(row) if j!=root] for i,row in enumerate(a) if i!=root])
def disk(r):
    b=4*r+1; v=lambda i,j:b+i*b+j%b
    e=[(v(i,j),v(i,j+1)) for i in range(r) for j in range(b)]
    e += [(v(i,j),v(i+1,j)) for i in range(r-1) for j in range(b)]
    e += [(v(r-1,j),j) for j in range(b)]
    return b,b*(r+1),e

def double(r):
    b,n,e=disk(r); f=lambda v:v if v<b else v+n-b
    return b,2*n-b,e+[(f(u),f(v)) for u,v in e]

def response_jac(r):
    b,n,e=disk(r);d=b-1;L=lap(n,e,[1]*len(e));D=[row[b:] for row in L[b:]]
    Di=inv(D); E=[row[b:] for row in L[:d]]
    H=eye(d)+[[0]*d]+[[(-x)%P for x in row] for row in mm(Di,tr(E))]
    coords=[(i,j) for i in range(d) for j in range(i,d)]
    js=[]
    for u,v in e:
        h=[(x-y)%P for x,y in zip(H[u],H[v])]
        js.append([h[i]*h[j]%P for i,j in coords])
    J=tr(js);Ji=inv(J);assert mm(J,Ji)==eye(len(e))
    C=pow(-1,n-b,P)*det(D)**2%P
    return J,Ji,C,coords

def interpolate(vals):
    """Coefficients of polynomial of degree < len(vals), values at 0,1,..."""
    n=len(vals); out=[0]*n; base=[1]; diff=[v%P for v in vals]; invfact=1
    for k in range(n):
        q=diff[0]*invfact%P
        for j,x in enumerate(base):out[j]=(out[j]+q*x)%P
        diff=[(diff[i+1]-diff[i])%P for i in range(len(diff)-1)]
        if k+1<n:
            new=[0]*(len(base)+1)
            for j,x in enumerate(base):new[j]=(new[j]-k*x)%P;new[j+1]=(new[j+1]+x)%P
            base=new;invfact=invfact*pow(k+1,-1,P)%P
    return out

def check_degeneration(r,samples):
    b,n,e=double(r);d=b-1;h=len(e)//2;J,Ji,C,coords=response_jac(r)
    print(f'r={r}: response Jacobian {h}x{h}, invertible mod {P}; C={C}')
    for k in range(samples):
        while True:
            Y=[[0]*d for _ in range(d)]
            for i,j in coords:Y[i][j]=Y[j][i]=RNG.randrange(-7,8)%P
            dy=det(Y)
            if dy:break
        z=[Y[i][j] for i,j in coords];ell=mv(Ji,z)
        def weights(t):return [(1+t*x)%P for x in ell]+[-1]*h
        # Degree <= n-1; interpolate ALL coefficients, not just evaluations.
        f=interpolate([tau(n,e,weights(t),b-1) for t in range(n)])
        assert f[:d]==[0]*d and f[d]==C*dy%P
        # Check leading numerator for three plus-disk inclusion probabilities.
        for j in (0,h//2,h-1):
            def numerator(t):
                c=weights(t);a=c.copy();a[j]=0
                return (tau(n,e,c,b-1)-tau(n,e,a,b-1))%P
            g=interpolate([numerator(t) for t in range(n)])
            assert g[:d-1]==[0]*(d-1)
            Jj=[[0]*d for _ in range(d)]
            for a,(i,k2) in enumerate(coords):Jj[i][k2]=Jj[k2][i]=J[a][j]
            trace=sum(mm(inv(Y),Jj)[i][i] for i in range(d))%P
            assert g[d-1]==C*dy*trace%P
        print(f'  sample {k+1}: exact leading determinant coefficient + 3 marginal coefficients passed')

def grid_embedding(r):
    """Return integer paths of H_r in a square grid, verify disjoint interiors."""
    b=4*r+1; lo=r+1; hi=3*r+1
    # Clockwise positions: top left->right, right top->bottom,
    # bottom right->left, left bottom->top. Offsets never hit corners.
    def pts(a):
        return ([(x,a) for x in range(-r+1,2)]+[(a,y) for y in range(0,-r,-1)]
                +[(x,-a) for x in range(0,-r,-1)]+[(-a,y) for y in range(-r+1,1)])
    def perimeter(a):
        return ([(x,a) for x in range(-a,a)]+[(a,y) for y in range(a,-a,-1)]
                +[(x,-a) for x in range(a,-a,-1)]+[(-a,y) for y in range(-a,a)])
    layers=[pts(a) for a in range(lo,hi+1)]; terminals=set(sum(layers,[])); assert len(terminals)==(2*r+1)*b
    paths=[]
    for i,a in enumerate(range(lo,hi+1)):
        if i==r:continue
        per=perimeter(a);idx=[per.index(p) for p in layers[i]];assert idx==sorted(idx)
        for j in range(b):
            l=idx[j];end=idx[(j+1)%b];end+=len(per)*(end<=l)
            paths.append([per[k%len(per)] for k in range(l,end+1)])
    for i in range(2*r):
        for j in range(b):paths.append([layers[i][j],layers[i+1][j]])
    seen=set();used=set()
    for path in paths:
        assert path[0] in terminals and path[-1] in terminals
        for u,v in zip(path,path[1:]):
            assert abs(u[0]-v[0])+abs(u[1]-v[1])==1
            e=tuple(sorted((u,v)));assert e not in used;used.add(e)
        for v in path[1:-1]:assert v not in seen and v not in terminals;seen.add(v)
    assert len(paths)==4*r*b
    assert max(max(abs(x),abs(y)) for x,y in terminals|seen)==hi
    print(f'r={r}: grid side {2*hi+1}, {len(terminals)} branch vertices, {len(paths)} disjoint paths')

def check_minor():
    # A triangle minor of a connected graph with a subdivision, parallel edge,
    # and outside vertices. Forest edges are 0-1, 3-4, 4-5.
    e=[(0,1),(3,4),(4,5),(1,2),(2,3),(0,3),(0,2),(1,5)]
    # Branch sets {0,1},{2},{3,4,5}; retained edges 3,4,5.
    x=[7,11,13];F=3;n=6
    def normalized(t):
        # Evaluate polynomial after removing negative powers using explicit tree enumeration.
        ans=0;num=[1,1,1]+x+[0,0]
        for ids in combinations(range(len(e)),n-1):
            parent=list(range(n))
            def root(a):
                while parent[a]!=a:a=parent[a]
                return a
            ok=True;z=1;fc=0
            for i in ids:
                a,b=e[i];a=root(a);b=root(b)
                if a==b:ok=False;break
                parent[a]=b;z=z*num[i]%P;fc+=i<F
            if ok:ans=(ans+z*pow(t,F-fc,P))%P
        return ans
    assert normalized(0)==(7*11+7*13+11*13)%P
    for t in range(1,6):assert normalized(t)==pow(t,F,P)*tau(n,e,[pow(t,-1,P)]*F+x+[0,0])%P
    print('Minor specialization: exact contraction/deletion check passed')

def check_mixed():
    m=2;n=3*m
    A=[[2,3],[5,7]];B=[[11,13],[17,19]];C=[[23,29],[31,37]]
    def f(x,y,z):
        M=eye(n)
        for i,j in product(range(m),repeat=2):
            M[i][m+j]=M[m+j][i]=x*A[i][j]
            M[m+i][2*m+j]=M[2*m+j][m+i]=y*B[i][j]
            M[i][2*m+j]=M[2*m+j][i]=z*C[i][j]
        return det(M)
    a=[interpolate([interpolate([interpolate([f(x,y,z) for z in range(n+1)])[1] for y in range(n+1)])[1] for x in range(n+1)])[1]]
    v=2*sum(mm(A,B)[i][j]*C[i][j] for i,j in product(range(m),repeat=2))%P
    assert a[0]==v
    print(f'Mixed cubic determinant coefficient: {a[0]} = 2 <AB,C> mod {P}')

if __name__=='__main__':
    check_degeneration(1,3);check_degeneration(2,1)
    for r in range(1,9):grid_embedding(r)
    check_minor();check_mixed();print('ALL FINITE CHECKS PASSED. These tests do not certify the imported theorem or asymptotic rank.')
