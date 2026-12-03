#!/usr/bin/env python3
"""Exact rational checks of the paper's identities. Requires SymPy.
Not a fast matrix-multiplication backend or an asymptotic benchmark.
"""
import json
import random
from math import comb
from pathlib import Path
import sympy as s

I = s.eye
R = s.Rational
kron = s.kronecker_product
rng = random.Random(20261202)
counts = {}

def check(label, condition):
    assert condition, label
    counts[label] = counts.get(label, 0) + 1

def randmat(n):
    return s.Matrix(n,n,lambda i,j:R(rng.randint(-3,3),rng.randint(1,5)))

def clock_test(n,a,ds,discrete):
    # Unnormalized clock w=1 is also valid; using rational w avoids radicals.
    w=s.Matrix([R(i+1,n+1) for i in range(n)])
    u=s.zeros(3*n,1); u[2*n:3*n,0]=w
    A=s.diag(*([a]*(2*n)+ds)); N=3*n
    D=A.diagonal(); v=kron(u,u)
    c=s.Matrix(n,n,lambda i,j:1/(1-ds[i]*ds[j]) if discrete else 1/(ds[i]+ds[j]))
    weight=s.diag(*[(w[l]**2*ds[l]**3/(1-a*ds[l])**2 if discrete else w[l]**2/(a+ds[l])**2) for l in range(n)])
    K=s.diag(*w)*c*weight*c.T*s.diag(*w)
    check('clock_kernel_invertible', K.det()!=0)
    j=s.diag(*[1/(1-D[i]*D[k]) if discrete else 1/(D[i]+D[k]) for i in range(N) for k in range(N)])
    P,Q,Rm=randmat(n),randmat(n),randmat(n)
    def cubic(P,Q,Rm):
        E=s.BlockMatrix([[s.zeros(n),Rm,P],[Rm.T,s.zeros(n),Q],[P.T,Q.T,s.zeros(n)]]).as_explicit()
        B=kron(E,A)+kron(A,E) if discrete else kron(E,I(N))+kron(I(N),E)
        B2=kron(E,E) if discrete else None
        # Recurrence from linear system, rather than enumerating paths.
        t=[j*v]
        for k in range(1,4):
            z=B*t[-1]
            if discrete and k>=2: z+=B2*t[-2]
            t.append(j*z if discrete else -j*z)
        check('vanishing_first_derivative', (v.T*t[1])[0]==0)
        return (v.T*t[3])[0]
    expected=(4 if discrete else -4)*s.trace(Rm.T*P*K*Q.T)
    check('discrete_cubic_identity' if discrete else 'continuous_cubic_identity', cubic(P,Q,Rm)==expected)
    for P1,Q1,R1 in [(s.zeros(n),Q,Rm),(P,s.zeros(n),Rm),(P,Q,s.zeros(n))]:
        check('all_three_directions_required',cubic(P1,Q1,R1)==0)

for n in (1,2,3):
    for _ in range(2):
        ds=[1+R(2*i-n+1,20) for i in range(n)]
        clock_test(n,s.Integer(1),ds,False)
        ds=[R(1,3)+R(2*i-n+1,20) for i in range(n)]
        clock_test(n,R(1,3),ds,True)
# Zero mean, mixed signs, and negative center (indefinite K_d is allowed).
clock_test(2,s.Integer(0),[R(-1,5),R(1,5)],True)
clock_test(3,R(-1,4),[R(-1,3),R(-1,4),R(-1,6)],True)

# Hadamard fixed-diagonal realization, with the measured coordinate fixed.
H=s.Matrix([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]])/2
D=s.diag(R(9,10),R(19,20),R(21,20),R(11,10))
check('hadamard_orthogonal',H*H.T==I(4))
check('hadamard_fixed_diagonal',list((H*D*H.T).diagonal())==[1]*4)
check('hadamard_fixed_measurement',H.T*s.Matrix([1,0,0,0])==s.ones(4,1)/2)

x=s.Symbol('x')
def companion_solve(A,u):
    if u==s.zeros(A.rows,1): return s.zeros(A.rows),0
    cols=[u]
    while True:
        K=s.Matrix.hstack(*cols)
        v=A*cols[-1]
        if s.Matrix.hstack(K,v).rank()==K.cols:
            c=-(K.T*K).inv()*K.T*v
            break
        cols.append(v)
    r=K.cols
    p=s.Poly(x**r+sum(c[i]*x**i for i in range(r)),x,domain=s.QQ)
    h=-s.invert(s.Poly(p.as_expr().subs(x,-x),x,domain=s.QQ),p)
    h=h.rem(p)
    hs=[None]*r;hs[-1]=h
    for j in range(r-2,-1,-1):
        hs[j]=(p.nth(j+1)*h-s.Poly(x,x,domain=s.QQ)*hs[j+1]).rem(p)
    L=s.Matrix(r,r,lambda i,j:hs[j].nth(i))
    C=s.zeros(r)
    for j in range(r-1): C[j+1,j]=1
    C[:,r-1]=-c
    e=s.eye(r)[:,0]
    check('companion_equation',C*L+L*C.T==e*e.T)
    return K*L*K.T,r

def independent(A,u,discrete=False):
    N=A.rows
    M=I(N*N)-kron(A,A) if discrete else kron(A,I(N))+kron(I(N),A)
    v=M.inv()*kron(u,u)
    return s.Matrix(N,N,list(v))

def exact_cont(A,u):
    X,r=companion_solve(A,u)
    check('lyapunov_residual',A*X+X*A==u*u.T)
    check('independent_continuous_solution',X==independent(A,u))
    return X,r

def exact_disc(A,u):
    N=A.rows; Z=(I(N)+A).inv(); B=(I(N)-A)*Z
    X,r=companion_solve(B,Z*u);X*=2
    check('stein_residual',X-A*X*A==u*u.T)
    check('independent_discrete_solution',X==independent(A,u,True))
    return X,r

def approx_check(A,u,X,rho,disc):
    N=A.rows; E=A if disc else A-I(N)
    check('row_sum_margin',max(sum(abs(E[i,j]) for j in range(N)) for i in range(N))<=rho)
    v=u;m=[(u.T*v)[0]]
    for k in range(1,10):v=E*v;m.append((u.T*v)[0])
    target=(u.T*X*u)[0]
    for L in (0,1,2,4,8):
        if disc:
            approx=sum(m[k]**2 for k in range(L+1));tail=rho**(2*(L+1))/(1-rho**2)
        else:
            approx=sum(R(1,2)*R(-1,2)**k*sum(comb(k,j)*m[j]*m[k-j] for j in range(k+1)) for k in range(L+1));tail=rho**(L+1)/(2*(1-rho))
        check('discrete_tail_bound' if disc else 'continuous_tail_bound',abs(target-approx)<=tail)

for N in (2,3,4,5):
    T=s.zeros(N)
    for i in range(N-1):T[i,i+1]=T[i+1,i]=R(i+1,20*N)
    u=I(N)[:,0]
    A=I(N)+T;X,r=exact_cont(A,u)
    check('cyclic_rank',r==N)
    approx_check(A,u,X,R(1,4),False)
    Ad=T+I(N)/3;Y,r=exact_disc(Ad,u)
    check('discrete_cyclic_rank',r==N)
    approx_check(Ad,u,Y,R(1,2),True)
    # Multiple eigenvalues or invisible invariant blocks: r=1.
    A2=s.diag(*([1]+[2]*(N-1)));X,r=exact_cont(A2,u)
    check('noncyclic_rank',r==1)
    Ad2=s.diag(*([R(1,4)]+[R(-1,3)]*(N-1)));Y,r=exact_disc(Ad2,u)
    check('discrete_noncyclic_rank',r==1)
    # A nondiagonal block isolated from the measured coordinate.
    if N>=3:
        B=I(N)+T;B[0,1]=B[1,0]=0
        X,r=exact_cont(B,u);check('invisible_block',r==1)

result={'status':'PASS','seed':20261202,'sympy_version':s.__version__,
        'checks':counts,'total_checks':sum(counts.values()),
        'scope':'Finite exact rational identity checks; not a proof of the upstream exponent or an empirical complexity benchmark.'}
out=Path(__file__).resolve().parent.parent/'verification.json'
out.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
