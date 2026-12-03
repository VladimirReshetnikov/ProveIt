#!/usr/bin/env python3
"""Check algebraic identities and examples, not the analytic minimax theorem.
Requires Python 3.10+, numpy. Run from the packet directory.
"""
import csv
import json
import math
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parent
checks = {}

def check(name, condition):
    if not condition:
        raise AssertionError(name)
    checks[name] = "PASS"


def geometry(Q, mu):
    """Q[x,y], positive mu. Orthonormalize H via Euclidean coordinates."""
    Q = np.asarray(Q, dtype=float)
    mu = np.asarray(mu, dtype=float)
    M = mu @ Q
    assert np.all(M > 0)
    _, _, vh = np.linalg.svd(np.sqrt(mu)[None,:], full_matrices=True)
    H = vh[1:].T / np.sqrt(mu)[:,None]
    K = (Q.T @ (mu[:,None] * H)) / M[:,None]
    G = K.T @ (M[:,None] * K)
    lam, U = np.linalg.eigh(G)
    assert np.all(lam > 0)
    phi = H @ U
    kphi = K @ U
    W = kphi / lam
    ell2 = (phi**2) @ (1/lam)
    return M, phi, kphi, lam, W, ell2


def close(a,b):
    return np.allclose(a,b,rtol=2e-10,atol=2e-10)

# Generic asymmetric channel, nonuniform positive reference.
Q = np.array([[.60,.10,.20,.10],[.15,.65,.05,.15],[.10,.20,.65,.05]])
mu = np.array([.16,.33,.51])
M, phi, kphi, lam, W, ell2 = geometry(Q,mu)
check('orthonormal mean-zero eigenbasis', close(phi.T @ (mu[:,None]*phi), np.eye(2)) and close(mu@phi, 0))
check('inverse-score Gram identity', close(W.T @ (M[:,None]*W), np.diag(1/lam)))
check('inverse-Fisher trace identity', close(mu@ell2, sum(1/lam)))
check('pointwise kernel variance identity', close(((phi@W.T)**2) @ M, ell2))
f = np.array([.2,-.1,0.]); f -= mu@f
pi = mu*(1+f)
check('affine forward identity', close(pi@Q/M, 1+kphi @ (phi.T@(mu*f))))
check('inverse score unbiasedness', close((pi@Q)@W, phi.T@(mu*f)))
beta = 1/(8*math.sqrt(math.log(4*len(mu)))*math.sqrt(max(ell2)))
z = np.array([.1,-.2]); xi=kphi/np.sqrt(lam)
density=1+beta*xi@z
fisher=beta**2*xi.T@((M/density)[:,None]*xi)
check('whitened Fisher bound on a valid perturbation', min(density)>=.5 and max(np.linalg.eigvalsh(fisher)) <= 2*beta**2)

# Identity channel: local A need not equal sqrt(trace).
M0, p0, k0, l0, w0, e0 = geometry(np.eye(3),mu)
check('identity nonuniform leverage',close(e0,1/mu-1))
check('A formula',close(mu@np.sqrt(e0),sum(np.sqrt(mu*(1-mu)))))
check('A squared can be strictly below trace',(mu@np.sqrt(e0))**2 < mu@e0)

# Independent heterogeneous binary channels, including asymmetric outputs.
channels = [np.array([[.8,.1,.1],[.2,.5,.3]]), np.array([[.7,.3],[.2,.8]]),np.array([[.9,.1],[.1,.9]])]
Js=[]
for C in channels:
    mix=C.mean(axis=0); h=(C[0]-C[1])/(2*mix)
    Js.append(float(mix@h**2))
Qp=channels[0]
for C in channels[1:]: Qp=np.kron(Qp,C)
Mp, pp, kp, lp, wp, ep=geometry(Qp,np.ones(8)/8)
want=math.prod(1+1/J for J in Js)-1
check('product spectral trace',close(sum(1/lp),want))
check('all heterogeneous product leverage scores equal trace',close(ep,want))

# Correlated additive experiment on 3 bits. A strictly positive mixture
# of two iid noise laws, neither independent unconditionally nor reset.
k=3
xs=list(product([-1,1],repeat=k))
reliabilities=[F(1,5),F(4,5)]
nu={z:sum(math.prod((1+r*t)/2 for t in z)/2 for r in reliabilities) for z in xs}
Qadd=np.array([[float(nu[tuple(a*b for a,b in zip(x,y))]) for y in xs] for x in xs])
Ma,pa,ka,la,wa,ea=geometry(Qadd,np.ones(len(xs))/len(xs))
rd={d:sum(r**d for r in reliabilities)/2 for d in range(1,k+1)}
trace=sum(F(math.comb(k,d),1)/rd[d]**2 for d in rd)
check('correlated additive spectral trace',close(sum(1/la),float(trace)))
check('transitive global conditional score variance',close(Qadd@(wa**2).sum(axis=1),float(trace)))
check('transitive constant leverage',close(ea,float(trace)))

# Exact symbolic-arithmetic values for same-mean hidden reliabilities.
with (ROOT/'same_mean_examples.csv').open('w',newline='') as handle:
    writer=csv.writer(handle)
    writer.writerow(['k','constant_half_trace','uniform_trace','reset_half_trace','constant_to_reset_ratio'])
    for k in range(1,65):
        fconst=sum(math.comb(k,d)*4**d for d in range(1,k+1))
        funif=sum(math.comb(k,d)*(d+1)**2 for d in range(1,k+1))
        freset=sum(math.comb(k,d)*4 for d in range(1,k+1))
        assert fconst==5**k-1
        assert funif==F(2)**(k-2)*(k*k+5*k+4)-1
        assert freset==4*(2**k-1)
        assert freset<=funif<=fconst
        writer.writerow([k,fconst,funif,freset,str(F(fconst,freset))])
check('64 exact same-mean formula checks',True)

# Test the endpoint correction for R/r~Beta(1,gamma), integer gamma.
# Its moments are exactly 1 / binomial(d+gamma,gamma).
endpoint=[]
for r in [F(1),F(2,3)]:
    p=1/(1+r*r)
    for gamma in [1,2,3]:
        vals=[]
        for k in [32,128,512]:
            # The tilted expectation normalized by the asymptotic factor,
            # evaluated with exact rational arithmetic.
            E=sum(F(math.comb(k,d))*p**d*(1-p)**(k-d)*math.comb(d+gamma,gamma)**2 for d in range(k+1))
            norm=(p*k)**(2*gamma)/math.factorial(gamma)**2
            ratio=float((E-(1+r**-2)**(-k))/norm)
            vals.append(ratio)
        assert abs(vals[-1]-1)<abs(vals[0]-1)
        endpoint.append(dict(endpoint=str(r),gamma=gamma,k=[32,128,512],ratio=vals))
check('six endpoint correction convergence illustrations',True)

# Constants used in the analytic proof.
check('prior normalizing and Fisher constants', (2+128/(64*math.log(8)))/(15/16)<4)
check('posterior fourth moment and interpolation constants',48/(15/16)<52 and (1/3)**1.5/math.sqrt(52)>1/40)
check('confidence amplification',math.exp(-257/18)<1e-6 and 2*math.exp(-257/18)<1/25600 and 1000/160>6)
check('cube accuracy conversion',8000*math.sqrt(3*math.log(2))<12000)
check('upper Markov constant',math.sqrt(3/28)<1/3)

report={
    'status':'all checks passed',
    'checks':checks,
    'generic_channel':{'eigenvalues':lam.tolist(),'leverage_squared':ell2.tolist(),'A':float(mu@np.sqrt(ell2)),'trace':float(sum(1/lam))},
    'heterogeneous_product':{'J':Js,'trace':want},
    'correlated_additive':{'k':3,'trace_exact':str(trace)},
    'endpoint_illustrations':endpoint,
    'scope':'Exact fraction checks for explicit cube expressions; floating-point linear algebra checks on finite examples; numerical constant inequalities. Not a proof of the universal theorem.'
}
(ROOT/'verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(f"PASS: {len(checks)} named checks; 64 exact formula rows; 6 endpoint illustrations")
