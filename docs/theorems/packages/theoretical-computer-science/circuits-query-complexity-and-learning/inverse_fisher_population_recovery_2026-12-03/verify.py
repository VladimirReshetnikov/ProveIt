#!/usr/bin/env python3
"""Finite exact checks for the inverse-Fisher population-recovery note.
Uses SymPy rational arithmetic; no network or randomized numerical solver.
This is a regression suite, not a verification of the statistical theorem.
"""
import itertools as it
import json
import math
import random
from fractions import Fraction as R
from pathlib import Path
import sympy as sp

rng = random.Random(20261203)
counts = {}
def check(group, condition):
    if not condition:
        raise AssertionError(group)
    counts[group] = counts.get(group, 0) + 1

def dist(n):
    w = [rng.randint(1, 20) for _ in range(n)]
    return [R(x, sum(w)) for x in w]

def asmat(a):
    return sp.Matrix(a)

def fisher(Q, p, C):
    """Q: outputs x inputs. C: mean-zero basis, input x tangent dimension."""
    M = Q * p
    D = sp.diag(*M)
    K = D.inv() * Q * sp.diag(*p)
    H = K * C
    F = H.T * D * H   # Fisher bilinear form in the given basis
    return M, K, H, F

# General rational channels: use a private reveal symbol for each latent input,
# guaranteeing identifiability, plus shared randomized symbols.
for N in range(2, 8):
    for _ in range(12):
        p = asmat(dist(N))
        cols = []
        for x in range(N):
            eta = R(rng.randint(1, 9), 10)
            cols.append([eta if i == x else 0 for i in range(N)]
                        + [(1-eta)*z for z in dist(3)])
        Q = asmat(cols).T
        C = sp.zeros(N, N-1)
        for j in range(N-1):
            C[j,j] = 1
            C[N-1,j] = -p[j]/p[N-1]
        M, K, H, F = fisher(Q, p, C)
        Fi = F.inv()
        G = H*Fi*C.T
        V = C*Fi*C.T
        # In fact E[g_x|X=z] = e_x(z), not just unbiasedness on tangent directions.
        check('general score conditional expectation', Q.T*G == sp.diag(*[1/z for z in p])-sp.ones(N))
        check('general score second moments', G.T*sp.diag(*M)*G == V)
        check('general signed estimator mass', G*p == sp.zeros(Q.rows,1))
        check('general trace identity', sp.trace(sp.diag(*p)*V) == sp.trace(Fi*C.T*sp.diag(*p)*C))
        for x in range(N):
            d = Fi*C[x,:].T  # unnormalized replacement direction
            check('replacement direction energy', (d.T*F*d)[0] == V[x,x])
            check('replacement direction evaluation', (C[x,:]*d)[0] == V[x,x])
        # Exact one-sample chi-square comparison on two local populations.
        coeff = asmat([R(rng.randint(-4,4),100) for j in range(N-1)])
        f = C*coeff
        mx = max(abs(t) for t in f)
        if mx > R(1,2):
            f = f/(2*mx)
        f2 = -f
        P = M + sp.diag(*M)*K*f
        P2 = M + sp.diag(*M)*K*f2
        chi = sum((a-b)**2/b for a,b in zip(P,P2))
        rhs = 2*sum(z*t*t for z,t in zip(M,K*(f-f2)))
        check('local chi-square comparison', chi <= rhs)


def walsh(k):
    n = 1 << k
    return asmat([[(-1)**((x&s).bit_count()) for s in range(1,n)] for x in range(n)])

# General asymmetric product experiments.
for k in range(1, 5):
    n = 1 << k
    for _ in range(4):
        channels = []
        js = []
        for i in range(k):
            a = R(rng.randint(1,4),10)
            b = R(rng.randint(6,9),10)
            Qi = asmat([[a,b],[1-a,1-b]])
            channels.append(Qi)
            js.append(sum((Qi[y,0]-Qi[y,1])**2/(2*(Qi[y,0]+Qi[y,1])) for y in range(2)))
        # Ordering of bits in Walsh matrix is little endian; Kronecker reverse.
        Q = sp.kronecker_product(*channels[::-1]) if k>1 else channels[0]
        p = sp.ones(n,1)/n
        C = walsh(k)
        M, K, H, F = fisher(Q,p,C)
        lambdas = [math.prod(js[i] for i in range(k) if s>>i&1) for s in range(1,n)]
        check('product Walsh Fisher diagonal', F == sp.diag(*lambdas))
        T = math.prod(1+1/j for j in js)-1
        check('product trace formula', sum(1/x for x in lambdas)==T)
        V = C*F.inv()*C.T
        check('product constant leverage', all(V[i,i]==T for i in range(n)))

# Observed correlated additive channels, with two arbitrary full-support noise laws.
for k in range(1,5):
    n = 1<<k
    C = walsh(k)
    p = sp.ones(n,1)/n
    for _ in range(5):
        r = dist(2)
        qs = [dist(n),dist(n)]
        Q = asmat([[r[e]*qs[e][y^x] for x in range(n)] for e in range(2) for y in range(n)])
        M,K,H,F = fisher(Q,p,C)
        h = [[sum(q[z]*(-1)**((s&z).bit_count()) for z in range(n)) for s in range(1,n)] for q in qs]
        lam = [sum(r[e]*h[e][j]**2 for e in range(2)) for j in range(n-1)]
        check('correlated Walsh Fisher diagonal', F==sp.diag(*lam))
        hid = [sum(r[e]*h[e][j] for e in range(2))**2 for j in range(n-1)]
        check('hidden environment eigenvalues', all(a>=b for a,b in zip(lam,hid)))
        Qh = asmat([[sum(r[e]*qs[e][y^x] for e in range(2)) for x in range(n)] for y in range(n)])
        check('hidden channel direct calculation', fisher(Qh,p,C)[-1]==sp.diag(*hid))
        if all(lam):
            G=H*F.inv()*C.T
            conditional = Q.T*asmat([sum(G[y,x]**2 for x in range(n))/n for y in range(Q.rows)])
            check('transitive global second moment', all(v==sum(1/l for l in lam) for v in conditional))

# Comonotone coupling of arbitrary finite marginals: compare to random joint laws.
for k in range(2,5):
    atoms = list(it.product([R(0),R(1,3),R(1)], repeat=k))
    for _ in range(12):
        prob = dist(len(atoms))
        marg = [[sum(p for p,a in zip(prob,atoms) if a[i]==v) for v in [R(0),R(1,3),R(1)]] for i in range(k)]
        breaks = sorted({R(0),R(1)}|{sum(m[:j]) for m in marg for j in (1,2)})
        com = []
        for l,r in zip(breaks,breaks[1:]):
            u = (l+r)/2
            a = tuple(next(v for j,v in enumerate([R(0),R(1,3),R(1)]) if u<sum(m[:j+1])) for m in marg)
            com.append((r-l,a))
        for s in range(1,1<<k):
            def moment(a): return math.prod(a[i]**2 for i in range(k) if s>>i&1)
            check('comonotone simultaneous moment maximization', sum(p*moment(a) for p,a in com)>=sum(p*moment(a) for p,a in zip(prob,atoms)))

# Arbitrary mask distributions, including exact optimal all-or-nothing design.
examples = []
for k in range(1,8):
    n = 1<<k
    for _ in range(25):
        p = dist(n)
        b = sum(p[i]*i.bit_count() for i in range(n))
        lam = [sum(p[t] for t in range(n) if t&s==s) for s in range(1,n)]
        optimum = R((n-1)*k)/b
        T = sum(1/j for j in lam)
        check('mask budget lower bound', T>=optimum)
        opt_p = [R(0)]*n
        opt_p[0]=1-b/k; opt_p[-1]=b/k
        opt_lam = [sum(opt_p[t] for t in range(n) if t&s==s) for s in range(1,n)]
        check('all-or-nothing exact optimum', sum(1/j for j in opt_lam)==optimum)
        if k>=2:
            check('mask strictness for intermediate masks', T>optimum)
    examples.append({'k':k,'independent_half_reveal':3**k-1,'comonotone_half_reveal':2*(2**k-1)})

# Exact localized direction and constants.
for n in range(3,10):
    eta=R(1,97)
    Q=sp.zeros(n+1,n)
    for i in range(n): Q[i,i]=eta if i<2 else 1
    Q[n,0]=Q[n,1]=1-eta
    p=sp.ones(n,1)/n
    C=sp.zeros(n,n-1)
    for j in range(n-1): C[j,j]=1; C[n-1,j]=-1
    M,K,H,F=fisher(Q,p,C)
    V=C*F.inv()*C.T
    target=[n-1+R(n,2)*(1/eta-1)]*2+[n-1]*(n-2)
    check('localized leverage', list(V.diagonal())==target)
    check('localized trace', sp.trace(V)/n==n-2+1/eta)
check('constant sample threshold', 8192*15**2==1843200)
check('failure probability arithmetic', (R(43,80)-R(4,15))/(1-R(4,15))==R(65,176)>R(1,3))
check('normal small-ball numeric inequality', 1/math.sqrt(2*math.pi)<0.4)
check('uniform accuracy range numeric inequality', 16*math.log(2)<100/9)

result={'status':'PASS','seed':20261203,'sympy_version':sp.__version__,'checks_by_group':counts,'total_checks':sum(counts.values()),'half_reveal_examples':examples,'limitations':'Exact finite algebraic identities plus two elementary numerical inequalities; not a formal proof of the minimax lower bound.'}
print(json.dumps(result,indent=2))
Path(__file__).with_name('verification.json').write_text(json.dumps(result,indent=2)+'\n')
