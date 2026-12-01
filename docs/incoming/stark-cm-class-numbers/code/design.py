#!/usr/bin/env python3
"""
design.py -- floating-point design of parameter sets for the master inequality (linear programming).

This file only PROPOSES parameters (rounded to exact decimals).  Nothing in the paper relies on the
floating-point numbers computed here: every proposed data set is certified independently by certify.py.

For fixed theta0 and degree n we maximise, over  u >= 0 (sum u = 1), c >= 0, omega >= 0, b >= 0,
        V = log 2 + (tau/4) D + n C - B ,
   tau = sum u_i s_i - sum c_j - sum omega_l >= 0,
   C   = (1/2) sum omega_l kappa_l + g(u,c) - log 2 - sum_p b_p,
   B   = (1/2) sum omega_l E_l,
subject to   b_p >= (pen(p^f) - sum omega_l W_l(p^f))/f      (primes p <= PLP, f <= fmax(p)),
             sum omega_l W_l(q) >= (1+slack) pen(q)          (sample points q in (PLP, e^LMAX]),
             the kernel inequality on the line Re(rho) = theta0, at sample points t = gamma^2 (with slack).
"""
import numpy as np, math, json, sys
from fractions import Fraction as Fr
from scipy import integrate, special, sparse
from scipy.optimize import linprog

EUL = 0.5772156649015329
PLP = 3000
def _primes(N):
    s = np.ones(N + 1, bool); s[:2] = False
    for i in range(2, int(N**0.5) + 1):
        if s[i]: s[i*i::i] = False
    return np.nonzero(s)[0].astype(float)
PR = _primes(PLP); LPs = np.log(PR)
PAIRS = [(i, f) for i, p in enumerate(PR) for f in range(1, max(1, int(math.log(1e7)/math.log(p))) + 1)]
XQ = np.array([f*LPs[i] for i, f in PAIRS]); FQ = np.array([f for _, f in PAIRS], float); IQ = np.array([i for i, _ in PAIRS])
TS = np.concatenate([[0.0], np.logspace(-12, 8, 600)])

def odl(v):
    v = np.abs(v)
    return np.where(v < 1, (1 - v)*np.cos(np.pi*v) + np.sin(np.pi*v)/np.pi, 0.0)

class Design:
    def __init__(self, theta0, fam, SU, SC, kslack=0.002, cslack=0.03, bF=None, gshift=0.0, LMAX=150.0):
        global XBIG, LMAX_
        self.LMAX = LMAX; LMAX_ = LMAX
        XBIG = np.unique(np.concatenate([np.linspace(np.log(PLP), min(LMAX, 150.0), 4000), np.geomspace(np.log(PLP), LMAX, 3000)]))
        self.XBIG = XBIG
        self.theta0 = theta0; self.b0 = (theta0 - 0.5) if bF is None else bF; self.fam = fam; self.gshift = gshift
        self.SU = np.array(SU, float); self.SC = np.array(SC, float)
        self.kslack, self.cslack = kslack, cslack
        self.KE = np.array([self.kappa_E(k, y) for k, y in fam])
        self.WQ = self.Wtab(XQ)
        self.LWB = np.array([np.log(XBIG) - XBIG/2 + self.logF(k, y, XBIG) for k, y in fam])   # log of the m=1 term of W_F(e^x)
    def F(self, kind, y):
        b0 = self.b0
        ch = lambda x: np.cosh(np.minimum(b0*x, 600.0))
        if kind == 'g': return lambda x: np.exp(-(x/y)**2)/ch(x)
        if kind == 'o': return lambda x: odl(x/y)/ch(x)
        if kind == 'e': return lambda x: np.exp(-y*np.abs(x))/ch(x)
    def logF(self, kind, y, x):
        lc = self.b0*x + np.log1p(np.exp(-2*self.b0*x)) - np.log(2)          # log cosh(b0 x)
        if kind == 'g': return -(x/y)**2 - lc
        if kind == 'e': return -y*x - lc
        with np.errstate(divide='ignore'):
            return np.log(odl(x/y)) - lc
    def kappa_E(self, kind, y):
        F = self.F(kind, y); b0 = self.b0
        w = lambda x: (1 - float(F(x)))*np.exp(x/2)/np.sinh(x) if x > 1e-12 else 0.0
        I = sum(integrate.quad(w, a, b, limit=400)[0] for a, b in [(0, 1), (1, 30), (30, 700)])
        def g(x):
            if kind == 'g': lead = np.exp(-(x/y)**2 + x/2 - b0*x)
            elif kind == 'e': lead = np.exp(-y*x + x/2 - b0*x)
            else: lead = float(odl(x/y))*np.exp(x/2 - b0*x)
            return 4*lead*(1 + np.exp(-x))/(1 + np.exp(-2*b0*x))
        up = y if kind == 'o' else (60*y + 200 if kind == 'g' else 80/(y + b0 - 0.5))
        E = integrate.quad(g, 0, up, limit=4000)[0]
        return np.pi/2 + EUL + np.log(8*np.pi) - I, E
    def Wtab(self, x, M=150):
        out = np.zeros((len(self.fam), len(x)))
        for i, (k, y) in enumerate(self.fam):
            F = self.F(k, y)
            for m in range(1, M): out[i] += x*np.exp(-m*x/2)*F(m*x)
        return out
    def solve(self, n, D=0.0, Cmin=None, taumin=None):
        SU, SC, KE = self.SU, self.SC, self.KE
        nf, nu, nc, npr = len(self.fam), len(SU), len(SC), len(PR)
        nv = nf + nu + nc + npr; io, iu, ic, ib = 0, nf, nf + nu, nf + nu + nc
        gu = -((SU + 1)/2)*np.log(np.pi) + special.gammaln((SU + 1)/2)
        gc = 0.5*(np.log(np.pi) - special.digamma((SC + self.gshift + 1)/2))
        def Tm(x):   # -pen(q) as a linear form in (u, c)
            return np.hstack([-np.log1p(np.exp(-np.outer(x, SU))), -x[:, None]/(np.exp(np.minimum(np.outer(x, SC), 700)) + 1)])
        cost = np.zeros(nv)
        cost[io:io+nf] = -(n*KE[:, 0]/2 - KE[:, 1]/2) + D/4
        cost[iu:iu+nu] = -n*gu - D/4*SU
        cost[ic:ic+nc] = -n*gc + D/4
        cost[ib:] = n
        # primes p > e^LMAX are not covered: Rosser--Schoenfeld tail, linear in (u, c)
        LMAX = self.LMAX; XBIG = self.XBIG
        cost[iu:iu+nu] += n*1.25506*SU*np.exp(LMAX*(1 - SU))/((SU - 1)*LMAX)
        cost[ic:ic+nc] += n*1.25506*SC*np.exp(LMAX*(1 - SC))/(SC - 1)
        rows = []; rhs = []
        m = len(XQ)
        rows.append(sparse.hstack([sparse.csr_matrix(-(self.WQ.T)/FQ[:, None]), sparse.csr_matrix(-Tm(XQ)/FQ[:, None]),
                                   sparse.csr_matrix((-np.ones(m), (np.arange(m), IQ)), shape=(m, npr))])); rhs.append(np.zeros(m))
        # covering of large q = e^x: rows scaled by e^{smin x}/x, built in the log domain
        smin = min(SC.min(), SU.min()); X = XBIG[:, None]
        Gm = np.exp(np.minimum(self.LWB.T + smin*X - np.log(X), 50.0))
        corr = lambda z: np.where(z < 30, np.log1p(np.exp(-np.minimum(z, 30)))*np.exp(np.minimum(z, 30)), 1.0)
        Pu = np.exp((smin - SU)[None, :]*X - np.log(X))*corr(X*SU[None, :])
        Pc = np.exp((smin - SC)[None, :]*X)/(1 + np.exp(-X*SC[None, :]))
        rows.append(sparse.hstack([sparse.csr_matrix(-Gm), sparse.csr_matrix(np.hstack([Pu, Pc])*(1 + self.cslack)),
                                   sparse.csr_matrix((len(XBIG), npr))])); rhs.append(np.zeros(len(XBIG)))
        r = np.zeros(nv); r[io:io+nf] = 1; r[iu:iu+nu] = -SU; r[ic:ic+nc] = 1
        rows.append(sparse.csr_matrix(r[None, :])); rhs.append([0.0])
        beta = self.theta0
        K = np.zeros((len(TS), nv))
        K[:, iu:iu+nu] = (1 + self.kslack)*0.5*np.log(((SU - beta)[None, :]**2 + TS[:, None])/((1 - beta)**2 + TS[:, None]))
        K[:, ic:ic+nc] = -(SC - beta)[None, :]/((SC - beta)[None, :]**2 + TS[:, None])
        rows.append(sparse.csr_matrix(K)); rhs.append(np.zeros(len(TS)))
        r = np.zeros(nv); r[iu:iu+nu] = (1 + 2*self.kslack)*0.5*((SU - beta)**2 - (1 - beta)**2); r[ic:ic+nc] = -(SC - beta)/(1 + (SC - beta)**2/1e7)
        rows.append(sparse.csr_matrix(r[None, :])); rhs.append([0.0])
        if Cmin is not None:   # per-degree constant C >= Cmin
            r = np.zeros(nv); r[io:io+nf] = -KE[:, 0]/2; r[iu:iu+nu] = -gu; r[ic:ic+nc] = -gc; r[ib:] = 1
            rows.append(sparse.csr_matrix(r[None, :])); rhs.append([-np.log(2) - Cmin])
        if taumin is not None: # tau >= taumin
            r = np.zeros(nv); r[io:io+nf] = 1; r[iu:iu+nu] = -SU; r[ic:ic+nc] = 1
            rows.append(sparse.csr_matrix(r[None, :])); rhs.append([-taumin])
        A = sparse.vstack(rows).tocsr(); b = np.concatenate(rhs)
        Aeq = np.zeros((1, nv)); Aeq[0, iu:iu+nu] = 1
        res = None
        for meth in ('highs', 'highs-ds', 'highs-ipm'):
            res = linprog(cost, A_ub=A, b_ub=b, A_eq=sparse.csr_matrix(Aeq), b_eq=[1.0], bounds=[(0, None)]*nv, method=meth)
            if res.status == 0: break
        if res.status != 0: return None
        x = res.x
        om, u, c = x[io:io+nf], x[iu:iu+nu], x[ic:ic+nc]
        tau = SU@u - c.sum() - om.sum()
        C = om@KE[:, 0]/2 + gu@u + gc@c - np.log(2) - x[ib:].sum(); B = om@KE[:, 1]/2
        return dict(V=math.log(2) + tau*D/4 + n*C - B, tau=tau, C=C, B=B,
                    omega=[(self.fam[i], float(om[i])) for i in range(nf) if om[i] > 1e-7],
                    u=[(float(SU[i]), float(u[i])) for i in range(nu) if u[i] > 1e-7],
                    c=[(float(SC[i]), float(c[i])) for i in range(nc) if c[i] > 1e-7])
    def dinkelbach(self, n, logH=0.0, iters=8):
        """minimise the bound  D = 4 (B - n C + log(H/2)) / tau  on log d_K for fields with h^- <= H"""
        D = 50.0*n + 200; sol = None
        for _ in range(iters):
            sol = self.solve(n, D)
            if sol is None or sol['tau'] < 1e-9: return None
            Dn = 4*(sol['B'] - n*sol['C'] + logH - math.log(2))/sol['tau']
            if Dn <= 0: return sol
            if abs(Dn - D) < 1e-6*max(1, D): break
            D = Dn
        return sol

def round_solution(sol, theta0, name, du=6, dc=5, dw=8):
    """exact decimals: u rounded (sum fixed to 1), c rounded up, omega rounded down (tau >= 0 enforced)"""
    u = [(s, Fr(round(w*10**du), 10**du)) for s, w in sol['u']]; u = [(s, w) for s, w in u if w > 0]
    k = max(range(len(u)), key=lambda i: u[i][1]); u[k] = (u[k][0], u[k][1] + 1 - sum(w for _, w in u))
    c = [(s, Fr(math.ceil(w*10**dc), 10**dc)) for s, w in sol['c'] if w > 1e-6]
    om = [(f, Fr(math.floor(w*10**dw), 10**dw)) for f, w in sol['omega']]; om = [(f, w) for f, w in om if w > 0]
    coef = sum(Fr(str(s))*w for s, w in u) - sum(w for _, w in c); tot = sum(w for _, w in om)
    if tot > coef:
        k = max(range(len(om)), key=lambda i: om[i][1]); om[k] = (om[k][0], om[k][1] - (tot - coef))
    fs = lambda w: f"{w.numerator}/{w.denominator}"
    out = dict(name=name, theta0=theta0, u=[(repr(s), fs(w)) for s, w in u], c=[(repr(s), fs(w)) for s, w in c],
                fam=[(f[0], repr(f[1]), fs(w)) for f, w in om])
    return out

def standard(tier):
    SU = [1.25, 1.5, 2.0, 2.5, 3.0, 4.0, 5.0, 6.0, 8.0]
    if tier.startswith('uni'):   # kernel on Re(rho) = 1 - b1, test functions H/cosh(x/2), g robust against shifts <= b1
        den = int(tier[3:] or 32)
        fam = [('g', y) for y in [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 20, 24, 32, 48, 64, 96]] + \
              [('o', y) for y in [4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 32, 48, 64]] + [('e', y) for y in [0.01, 0.02, 0.03, 0.05, 0.1, 0.2, 0.4, 0.8]]
        SC = [1.01, 1.015, 1.02, 1.03, 1.04, 1.05, 1.075, 1.1, 1.125, 1.15, 1.2, 1.25, 1.3, 1.4, 1.5, 1.75, 2.0, 2.5, 3.0, 4.0, 5.0, 6.0, 8.0, 12.0]
        return Design(1 - 1/den, fam, SU, SC, bF=0.5, gshift=1/den, LMAX=3000.0), f"{den-1}/{den}"
    if tier == 'rh':
        fam = [('o', y) for y in [1, 1.5, 2, 2.5, 3, 3.5, 4, 4.5, 5, 5.5, 6, 6.5, 7, 7.25, 7.5, 7.75, 8, 9, 10]] + \
              [('g', y) for y in [1, 1.5, 2, 2.5, 3, 3.5, 4, 4.5, 5, 6]] + [('e', y) for y in [0.55, 0.6, 0.7, 0.8, 1.0, 1.5, 2.5]]
        SC = [1.05, 1.1, 1.15, 1.2, 1.25, 1.3, 1.35, 1.4, 1.5, 1.6, 1.75, 2.0, 2.5, 3.0, 4.0, 5.0, 6.0, 8.0, 12.0]
        return Design(0.5, fam, SU, SC), "1/2"
    fam = [('g', y) for y in [1, 1.5, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 20, 24, 32]] + \
          [('o', y) for y in [2, 3, 4, 6, 8, 10, 12, 14, 16, 18, 20, 24]] + [('e', y) for y in [0.1, 0.2, 0.4, 0.8, 1.5, 2.5]]
    SC = [1.05, 1.075, 1.1, 1.125, 1.15, 1.2, 1.25, 1.3, 1.4, 1.5, 1.75, 2.0, 2.5, 3.0, 4.0, 5.0, 6.0, 8.0, 12.0]
    return Design(31/32, fam, SU, SC), "31/32"
