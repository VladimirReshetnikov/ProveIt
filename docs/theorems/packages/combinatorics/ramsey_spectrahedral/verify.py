#!/usr/bin/env python3
"""Finite exact checks supporting the paper, not a proof of general results."""
import itertools as it
import numpy as np
import sympy as sp

P = 1009

def rank_mod(rows, p=P):
    """Exact elimination in F_p; no floating point."""
    a = np.asarray(rows, dtype=np.int64).copy() % p
    r = 0
    for j in range(a.shape[1]):
        nz = np.flatnonzero(a[r:,j])
        if not len(nz):
            continue
        k = r + int(nz[0])
        a[[r,k]] = a[[k,r]]
        a[r,j:] = (a[r,j:] * pow(int(a[r,j]), -1, p)) % p
        if r+1 < len(a):
            a[r+1:,j:] = (a[r+1:,j:] - a[r+1:,j,None] * a[r,j:]) % p
        r += 1
        if r == len(a):
            break
    return r

def anchors(n, m):
    """Frames scaled by 5, exactly integer. Fill unused rows greedily."""
    e = 5*np.eye(m, dtype=np.int64)
    # 3/5 e_i + 4/5 e_j, but all columns are scaled by 5.
    def unit(i,j,a,b):
        z=np.zeros(m,dtype=np.int64); z[i]=a; z[j]=b; return z
    def fill(cols, used):
        y=np.zeros((m,n),dtype=np.int64)
        free=iter(i for i in range(m) if i not in used)
        for a in range(n):
            y[:,a]=cols[a] if a in cols else e[next(free)]
        return y
    def signs(y, cols):
        for sign in it.product([-1,1], repeat=len(cols)):
            z=y.copy()
            for a,s in zip(cols,sign): z[:,a]*=s
            yield z
    for a in range(n):
        for i in range(m):
            y=fill({a:e[i]}, {i})
            for z in signs(y,[a]):
                yield z; yield -z
    for a,b in it.combinations(range(n),2):
        for i,j in it.permutations(range(m),2):
            yield from signs(fill({a:e[i],b:e[j]}, {i,j}),[a,b])
        for i,j in it.combinations(range(m),2):
            yield from signs(fill({a:unit(i,j,3,4),b:unit(i,j,-4,3)}, {i,j}),[a,b])
    for a in range(n):
        for i,j in it.combinations(range(m),2):
            for z in [e[i],e[j],unit(i,j,3,4)]:
                yield fill({a:z}, {i,j})

def check_anchors(n):
    m=3*n; d=m*n
    frames=list({tuple(y.T.ravel()):y for y in anchors(n,m)}.values())
    x=np.array([y.T.ravel() for y in frames],dtype=np.int64)
    for y in frames:
        assert np.array_equal(y.T@y,25*np.eye(n,dtype=np.int64))
    i,j=np.triu_indices(d)
    # Evaluate 25 times the ordinary monomial rows: constant, linear, quadratic.
    rows=np.column_stack([np.full(len(x),25),5*x,x[:,i]*x[:,j]])
    r=rank_mod(rows)
    target=1+d+d*(d+1)//2-n*(n+1)//2
    assert r==target,(n,r,target)
    print(f'anchor n={n}, m={m}: {len(frames)} distinct candidates, rank mod {P}={r}, exact rank={target}')

def check_averaging(m):
    h=m.bit_length() # ceil(log2(m+1))
    # labels 1,...,m are distinct nonzero h-bit vectors.
    signs=np.array([[(-1)**((v&j).bit_count()%2) for j in range(1,m+1)] for v in range(2**h)],dtype=np.int64)
    assert np.array_equal(signs.sum(axis=0),np.zeros(m,dtype=np.int64))
    assert np.array_equal(signs.T@signs,(2**h)*np.eye(m,dtype=np.int64))
    G=[]
    for s in signs:
        for k in range(m):
            G.append(np.diag(s)@np.roll(np.eye(m,dtype=np.int64),k,axis=0))
    G=np.array(G)
    assert np.all(G.sum(axis=0)==0)
    # Check on a basis of all, not merely symmetric, matrices.
    for i,j in it.product(range(m),repeat=2):
        z=np.zeros((m,m),dtype=np.int64); z[i,j]=1
        lhs=(G.transpose(0,2,1)@z@G).sum(axis=0)
        rhs=(2**h)*(i==j)*np.eye(m,dtype=np.int64)
        assert np.array_equal(lhs,rhs)
    print(f'averaging m={m}: {len(G)} signed shifts; all {m*m} matrix-unit identities verified')

def check_gram():
    T,U=sp.symbols('T U',real=True)
    c=lambda t:(1-t*t)/(1+t*t)
    s=lambda t:2*t/(1+t*t)
    delta=-2*(T-U)**2/((1+T*T)*(1+U*U))
    assert sp.factor(c(T)*c(U)+s(T)*s(U)-1-delta)==0
    matrices=[sp.eye(2)/2,
              sp.Matrix([[sp.Rational(1,2),sp.Rational(1,8)],[sp.Rational(1,8),sp.Rational(1,2)]]),
              sp.diag(sp.Rational(3,4),sp.Rational(1,4),sp.Rational(1,2)),
              sp.diag(sp.Rational(1,2),sp.Rational(3,4),sp.Rational(1,4))]
    for B in matrices:
        n=B.rows; C=(sp.eye(n)-B).cholesky().T; D=B.cholesky().T
        Y=lambda t:sp.Matrix.vstack(C,c(t)*D,s(t)*D)
        assert (C.T*C-(sp.eye(n)-B)).applyfunc(sp.simplify)==sp.zeros(n)
        assert (D.T*D-B).applyfunc(sp.simplify)==sp.zeros(n)
        assert (Y(T).T*Y(U)-sp.eye(n)-delta*B).applyfunc(sp.simplify)==sp.zeros(n)
    print(f'mixed Gram: {len(matrices)} exact symbolic examples (including off-diagonal B)')
    # Rational rectangular factor (four-square version), with non-diagonal data.
    B=matrices[1]
    L=sp.Matrix([[1,sp.Rational(1,4)],[0,1]])
    # 1/2=(1/2)^2+(1/2)^2; 15/32=(20/32)^2+(8/32)^2+(4/32)^2.
    D=sp.zeros(8,2)
    D[0,0]=D[1,0]=sp.Rational(1,2)
    for k,a in enumerate([20,8,4,0]): D[4+k,1]=sp.Rational(a,32)
    assert D.T*D==sp.diag(sp.Rational(1,2),sp.Rational(15,32))
    assert (D*L).T*(D*L)==B
    print('rational factor: exact 8-by-2 factor of a nondiagonal positive-definite rational matrix')
    # A full, nonconstant matrix weight on a three-column elliptope slice.
    x,y,z=sp.symbols('x y z',real=True)
    H=sp.Matrix([[1,x,y],[x,1,z],[y,z,1]])
    A1=sp.diag(1,-1,0); A2=sp.diag(0,1,-1)
    assert sp.trace(A1*H)==sp.trace(A2*H)==0
    assert sp.expand(H.det()-(1+2*x*y*z-x*x-y*y-z*z))==0
    assert sp.trace(A1*sp.diag(2,1,1))!=0
    print('elliptope: two linear equations, determinant boundary and a strict spherical-only metric verified')
    n=3;m=9;d=27;q=2
    bound=1+d+d*(d+1)//2-n*(n+1)//2+(q+1)*m*(2**m.bit_length())
    assert bound==832
    print('elliptope: point upper bound =',bound)

if __name__=='__main__':
    assert sp.isprime(P)
    for n in (1,2,3): check_anchors(n)
    for m in (3,6,9): check_averaging(m)
    check_gram()
    print('All finite checks passed. General claims rely on the written proof and imported criterion.')
