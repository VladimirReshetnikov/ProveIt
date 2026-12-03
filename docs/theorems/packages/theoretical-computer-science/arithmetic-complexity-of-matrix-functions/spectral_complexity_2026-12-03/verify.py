#!/usr/bin/env python3
"""Finite checks of the new spectral-jet identities, not proof verification.
Run: python verify.py  (requires numpy, scipy, sympy).
"""
import math
from fractions import Fraction as F
import numpy as np
import scipy.linalg as la
import sympy as sp


def exact_compression():
    # Rational Householder matrices for mass vectors of norm 3.
    masses = [[1, 4, 4], [4, 1, 4], [4, 4, 1]]
    Q, D = [], []
    for sizes in masses:
        v = sp.Matrix([math.isqrt(x) for x in sizes])
        w = v - sp.Matrix([3, 0, 0])
        H = sp.eye(3) - 2*w*w.T/(w.T*w)[0]
        q = H[:, 1:]
        assert q.T*q == sp.eye(2) and q.T*v == sp.zeros(2, 1)
        Q.append(q)
        D.append(sp.diag(*v))
    U = sp.Matrix([[2, 1], [-3, 4]])
    V = sp.Matrix([[1, 5], [2, -1]])
    W = sp.Matrix([[2, -3], [4, 1]])
    X = D[0]*Q[0]*U*Q[1].T*D[1]
    Y = D[1]*Q[1]*V*Q[2].T*D[2]
    Z = D[0]*Q[0]*W*Q[2].T*D[2]
    for X0 in [X, Y, Z]:
        assert X0*sp.ones(3, 1) == sp.zeros(3, 1)
        assert sp.ones(1, 3)*X0 == sp.zeros(1, 3)
    # Build actual branch sets and crossing directions, not just compressed blocks.
    groups = []
    start = 0
    for sizes in masses:
        branch = []
        for size in sizes:
            branch.append(list(range(start, start+size)))
            start += size
        groups.append(branch)
    n = start+1  # one unused vertex
    P = sp.zeros(n, 10)
    for idx, branch in enumerate(sum(groups, [])):
        for v in branch:
            P[v, idx] = 1/sp.sqrt(len(branch))
    P[n-1, 9] = 1
    assert P.T*P == sp.eye(10)
    def direction(i, j, weight):
        H = sp.zeros(n)
        for p, a in enumerate(groups[i]):
            for q, b in enumerate(groups[j]):
                w = weight[p,q]
                u, v = a[0], b[-1]
                H[u,u] += w; H[v,v] += w
                H[u,v] -= w; H[v,u] -= w
        return P.T*H*P
    HX, HY, HZ = direction(0, 1, X), direction(1, 2, Y), direction(0, 2, Z)
    assert all(sp.trace(H) == 0 for H in (HX, HY, HZ))
    assert HX[:3, 3:6] == -Q[0]*U*Q[1].T
    assert HY[3:6, 6:9] == -Q[1]*V*Q[2].T
    assert HZ[:3, 6:9] == -Q[0]*W*Q[2].T
    expected = -sp.trace(U*V*W.T)
    assert expected != 0 and sp.trace(HX*HY*HZ) == expected
    # Pure trace test including nonzero compressed diagonal entries.
    X0 = sp.Matrix([[2, 1, 0], [0, 3, 1], [1, 2, 4]])
    Y0 = sp.Matrix([[1, 2, 3], [4, 5, 6], [7, 8, 9]])
    Z0 = sp.Matrix([[1, 0, 2], [1, 1, 3], [0, 4, 2]])
    pure = sp.trace(direction(0,1,X0)*direction(1,2,Y0)*direction(0,2,Z0))
    rhs = -sum(X0[i,j]*Y0[j,k]*Z0[i,k]/sp.Integer(masses[0][i]*masses[1][j]*masses[2][k])
               for i in range(3) for j in range(3) for k in range(3))
    assert pure == rhs
    print(f"exact weighted traceless triangle: N={n}, d=10, trace={expected}; pure triangle={pure} [PASS]")


def symbolic_cubics():
    # Traceless perturbation; formal second and third moments are independent.
    d, b, alpha, t2, t3, x = sp.symbols('d b alpha t2 t3 x', positive=True)
    tr_exp = d + b**2*t2*x**2/2 - b**3*t3*x**3/6
    log_exp = sp.log(d) + (tr_exp-d)/d  # valid to cubic order
    mean = (-b**2*t2*x**2 + b**3*t3*x**3/2)/d
    second = (b**2*t2*x**2 - b**3*t3*x**3)/d
    log_alpha = sp.log(d) + (alpha**2*b**2*t2*x**2/2-alpha**3*b**3*t3*x**3/6)/d
    coeffs = [sp.expand(log_exp).coeff(x,3)*6/t3,
              sp.expand(log_exp+mean).coeff(x,3)*6/t3,
              sp.expand((log_alpha-alpha*log_exp)/(1-alpha)).coeff(x,3)*6/t3,
              sp.expand(second).coeff(x,3)*6/t3]
    targets = [-b**3/d, 2*b**3/d, alpha*(alpha+1)*b**3/d, -6*b**3/d]
    assert all(sp.simplify(c-v)==0 for c,v in zip(coeffs,targets))
    print("symbolic log Z / Gibbs / Renyi / heat-capacity cubic coefficients [PASS]")


def jet_mul(a,b):
    return np.array([sum(a[i]*b[m^i] for i in range(8) if i&m==i) for m in range(8)])

def jet_log(z):
    a = z.copy()/z[0]; a[0]=0
    result = a - jet_mul(a,a)/2 + jet_mul(jet_mul(a,a),a)/3
    result[0] = np.log(z[0])
    return result

def jet_inverse(z):
    a = z.copy()/z[0]; a[0]=0
    result = -a+jet_mul(a,a)-jet_mul(jet_mul(a,a),a)
    result[0]=1
    return result/z[0]

def matrix_jet(A, dirs, beta):
    """Multiaffine nilpotent lift in 3 variables; (0,m) block is coefficient."""
    n = len(A)
    M = np.kron(np.eye(8), A)
    for s in range(8):
        for i,H in enumerate(dirs):
            if not (s & (1<<i)):
                t=s|(1<<i)
                M[s*n:(s+1)*n,t*n:(t+1)*n]=H
    E = la.expm(-beta*M)
    E1 = M@E; E2=M@E1
    return [np.array([np.trace(T[:n,m*n:(m+1)*n]) for m in range(8)]) for T in (E,E1,E2)]


def numerical_contraction():
    # Unequal branch sizes, actual tree Laplacians, one unused vertex.
    sizes=[[1,2],[3,1],[2,1]]
    groups=[]; k=0
    for group in sizes:
        g=[]
        for m in group:
            g.append(list(range(k,k+m))); k+=m
        groups.append(g)
    N=k+1; d=7
    def add_edge(L,u,v,w):
        L[u,u]+=w; L[v,v]+=w; L[u,v]-=w; L[v,u]-=w
    B=np.zeros((N,N))
    for branch in sum(groups,[]):
        for u,v in zip(branch,branch[1:]): add_edge(B,u,v,1)
    basis=[]
    for g in sizes:
        r=np.sqrt(np.array(g,float)); basis.append(np.array([r[1],-r[0]])/np.linalg.norm(r))
    def make_dir(i,j,scalar):
        x=scalar*np.outer(np.sqrt(sizes[i])*basis[i],np.sqrt(sizes[j])*basis[j])
        H=np.zeros((N,N))
        for p,br1 in enumerate(groups[i]):
            for q,br2 in enumerate(groups[j]): add_edge(H,br1[0],br2[-1],x[p,q])
        return H
    # Tr(UVW^T)=2*3*4=24, scale chosen to avoid tiny target values.
    dirs=[make_dir(0,1,2),make_dir(1,2,3),make_dir(0,2,4)]
    P=np.zeros((N,d))
    for i,br in enumerate(sum(groups,[])+[[N-1]]): P[br,i]=1/math.sqrt(len(br))
    HD=[P.T@H@P for H in dirs]
    triangle=np.trace(HD[0]@HD[1]@HD[2]); assert abs(triangle+24)<1e-10
    a,beta,alpha=0.7,0.8,2.3
    expected=triangle*np.array([-beta**3*math.exp(-beta*a),-beta**3/d,2*beta**3/d,
                               alpha*(alpha+1)*beta**3/d,-6*beta**3/d])
    def values(A,hs):
        z,z1,z2=matrix_jet(A,hs,beta)
        za=matrix_jet(A,hs,alpha*beta)[0]
        logz=jet_log(z); inv=jet_inverse(z)
        mean=jet_mul(z1,inv)
        ent=logz+beta*mean
        ren=(jet_log(za)-alpha*logz)/(1-alpha)
        cap=beta**2*(jet_mul(z2,inv)-jet_mul(mean,mean))
        return np.array([z[7],logz[7],ent[7],ren[7],cap[7]])
    # First verify the exact compressed scalar coefficients numerically.
    got=values(a*np.eye(d),HD)
    assert np.allclose(got,expected,rtol=1e-10,atol=1e-10)
    errors=[]
    for t in (10,100,1000,10000):
        got=values(a*np.eye(N)+t*B,dirs)
        err=np.max(np.abs(got-expected)/np.maximum(1,np.abs(expected)))
        errors.append(err)
        print(f"contraction t={t:5d}: max scaled error={err:.6g}")
    assert errors[-1]<0.005 and errors[-1]<errors[0]/20
    print("numerical spectral-jet contraction (five statistics) [PASS]")


def walk_moments(rows,J):
    n=len(rows); out=[F(0)]*(J+1)
    def visit(root,v,k,p):
        if v==root: out[k]+=p
        if k<J:
            for w,a in rows[v]: visit(root,w,k+1,p*a)
    for v in range(n): visit(v,v,0,F(1))
    return out


def sparse_checks():
    n=7; A=[[F(0) for _ in range(n)] for _ in range(n)]
    for i,j,w in [(0,1,F(1,9)),(1,2,F(2,9)),(2,3,F(1,5)),(3,4,F(1,6)),
                  (4,5,F(1,8)),(5,6,F(1,7)),(6,0,F(1,10)),(1,5,F(1,11))]:
        A[i][i]+=w; A[j][j]+=w; A[i][j]-=w; A[j][i]-=w
    rows=[[(j,a) for j,a in enumerate(row) if a] for row in A]
    J=8
    moments=walk_moments(rows,J)
    B=sp.Matrix(A)
    R=sp.eye(n)
    for k in range(J+1):
        assert moments[k] == sp.trace(R)
        R=R*B
    # Direct eigensolver only for checking the error of a small test.
    lam=la.eigvalsh(np.array(A,float))
    C=max(2*sum(abs(v) for j,v in enumerate(row) if i!=j) for i,row in enumerate(A))
    for u in [F(1),F(3,2)]:
        for j in range(3):
            K=J-j
            approx=sum((-u)**k*moments[j+k]/math.factorial(k) for k in range(K+1))
            true=np.sum(lam**j*np.exp(-float(u)*lam))
            bound=n*C**j*(u*C)**(K+1)/math.factorial(K+1)
            assert abs(float(approx)-true) <= float(bound)+1e-12
    print("exact sparse-walk moments and Taylor remainder bounds [PASS]")

if __name__ == '__main__':
    exact_compression()
    symbolic_cubics()
    numerical_contraction()
    sparse_checks()
    print('All finite checks passed. No claim of formal proof verification.')
