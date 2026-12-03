#!/usr/bin/env python3
"""Exact rational checks of cyclic spectral identities; not an asymptotic proof."""
import itertools, json, random
from pathlib import Path
import sympy as sp
rng = random.Random(3796)
s = sp.Symbol('s')
checks = {}
def check(name, condition):
    assert bool(condition), name
    checks[name] = checks.get(name, 0) + 1
def cayley(K):
    I = sp.eye(K.rows)
    return (I + K/2) * (I - K/2).inv()
def random_rotation(d):
    Q = sp.eye(d)-sp.ones(d)/d
    T = sp.Matrix(d, d, lambda i,j: rng.randint(-2,2))
    return cayley(Q*(T-T.T)*Q)
def build(U, b, a):
    k,d=len(U),U[0].rows
    E=sp.ones(d)/d; C=sp.zeros(k*d)
    for i,V in enumerate(U):
        j=(i+1)%k
        C[i*d:(i+1)*d,j*d:(j+1)*d]=V-E
        C[j*d:(j+1)*d,i*d:(i+1)*d]=(V-E).T
    return (1-b)*sp.eye(k*d)+b*sp.ones(k*d)+a*C
def plus_char(M):
    return sp.Poly.from_list((-M).charpoly().all_coeffs(),s)
def adj(k):
    A=sp.zeros(k)
    for i in range(k): A[i,(i+1)%k]=A[(i+1)%k,i]=1
    return A
def matching_poly(k,t,a):
    return sp.Poly(sum((-1)**j*sp.Integer(k)/(k-j)*sp.binomial(k-j,j)*(s+t)**(k-2*j)*a**(2*j) for j in range(k//2+1)),s)
def polyeval(poly,arg):
    out=sp.Poly(0,s)
    for c in poly.all_coeffs():out=out*arg+c
    return out
def exact_identity(k,d):
    N=k*d;b=sp.Rational(1,20*N);a=b/2;t=1-b
    U=[random_rotation(d) for _ in range(k)]
    for V in U:
        check('rational_orthogonal',V.T*V==sp.eye(d) and V.det()==1)
        check('fixes_ones',V*sp.ones(d,1)==sp.ones(d,1))
    A=build(U,b,a); A0=build([sp.eye(d)]*k,b,a)
    check('symmetry_diagonal_positive',A==A.T and all(A[i,i]==1 for i in range(N)) and all(v>0 for v in A))
    check('row_sums',A*sp.ones(N,1)==(1+(N-1)*b)*sp.ones(N,1))
    check('positive_definite_certificate',all(sum(abs(A[i,j]) for j in range(N) if i!=j)<1 for i in range(N)))
    char=plus_char(A);base=plus_char(A0)
    check('first_k_minus_one_coefficients_fixed',char.all_coeffs()[:k]==base.all_coeffs()[:k])
    check('nonconstant_full_spectrum_example',char!=base)
    for j in range(1,k):
        for S in itertools.combinations(range(k),j):
            idx=[i*d+r for i in S for r in range(d)]
            check('proper_block_spectra',plus_char(A.extract(idx,idx))==plus_char(A0.extract(idx,idx)))
    H=sp.eye(d)
    for V in U:H=H*V
    p=matching_poly(k,t,a);c=(-1)**(k-1)*a**k;D0=p+2*c
    check('matching_polynomial',D0==plus_char(t*sp.eye(k)+a*adj(k)))
    L=sp.Poly((s+t+b*N)*(s+t)**(k-1),s)
    # Divide out the common-ones eigenvalue p+2c to restrict to W.
    rhs,rem=divmod(L*polyeval(plus_char(c*(H+H.T)),p),D0)
    check('holonomy_divisibility',rem.is_zero)
    check('full_characteristic_identity',rhs==char)
    jet=2*c*L*D0**(d-2)
    check('jet_degree',jet.degree()==N-k)
    check('jet_all_high_coefficients_nonzero',all(v*c>0 for v in jet.all_coeffs()))
def skew_triplet(m):
    d=6*m
    while True:
        A,B,C=[sp.Matrix(m,m,lambda i,j:rng.randint(-3,3)) for _ in range(3)]
        target=sp.trace(A*B*C)
        if target:break
    X,Y,Z=sp.zeros(3*m),sp.zeros(3*m),sp.zeros(3*m)
    X[:m,m:2*m]=A;X[m:2*m,:m]=-A.T
    Y[m:2*m,2*m:]=B;Y[2*m:,m:2*m]=-B.T
    Z[2*m:,:m]=C;Z[:m,2*m:]=-C.T
    T=sp.zeros(d,3*m)
    for j in range(3*m):T[2*j,j]=1;T[2*j+1,j]=-1
    K=[T*V*T.T/2 for V in (X,Y,Z)]
    check('skew_zero_sum',all(V.T==-V and V*sp.ones(d,1)==sp.zeros(d,1) for V in K))
    check('matrix_multiplication_trace_embedding',sp.trace(K[0]*K[1]*K[2])==target)
    return K,target
def jet_check(k,m):
    d=6*m;N=k*d;b=sp.Rational(1,12*N);a=b/2;t=1-b
    K,target=skew_triplet(m); A0=build([sp.eye(d)]*k,b,a);D=[]
    for i,V in enumerate(K):
        j=(i+1)%k;P=sp.zeros(N)
        P[i*d:(i+1)*d,j*d:(j+1)*d]=a*V
        P[j*d:(j+1)*d,i*d:(i+1)*d]=-a*V;D.append(P)
    p=matching_poly(k,t,a);c=(-1)**(k-1)*a**k;D0=p+2*c
    L=sp.Poly((s+t+b*N)*(s+t)**(k-1),s)
    jet=2*c*target*L*D0**(d-2)
    for shift in (0,1,3):
        M=A0+shift*sp.eye(N);inv=M.inv();P,Q,R=[inv*V for V in D];tr=sp.trace
        # Independent coefficient via log determinant expansion of det(I+xP+yQ+zR).
        coeff=(tr(P)*tr(Q)*tr(R)-tr(P)*tr(Q*R)-tr(Q)*tr(P*R)-tr(R)*tr(P*Q)+tr(P*Q*R)+tr(P*R*Q))
        check('direct_cubic_jet',M.det()*coeff==jet.eval(shift))
    power={0:sp.eye(N)};matjet={0:A0,1:D[0],2:D[1],4:D[2]}
    for ell in range(1,k+3):
        nxt={}
        for i,P in power.items():
            for j,Q in matjet.items():
                if i&j:continue
                mask=i|j;nxt[mask]=nxt.get(mask,sp.zeros(N))+P*Q
        power=nxt;v=sp.trace(power.get(7,sp.zeros(N)))
        if ell<k:check('lower_trace_moments_constant_jet',v==0)
        else:check('higher_trace_moments_nonzero_jet',v*target>0)
        if ell==k:check('first_trace_moment_exact_jet',v==2*k*a**k*target)
def main():
    for k in (3,4,5,6):exact_identity(k,3)
    for k,m in [(3,1),(4,1),(5,1),(3,2)]:jet_check(k,m)
    record={'seed':3796,'method':'exact SymPy rational matrices and polynomial arithmetic','checks':checks,'total_passed':sum(checks.values()),'limitations':'Finite algebraic sanity checks only; no formal proof or complexity experiment.'}
    print(json.dumps(record,indent=2));Path(__file__).with_name('verification.json').write_text(json.dumps(record,indent=2)+'\n')
if __name__=='__main__':main()
