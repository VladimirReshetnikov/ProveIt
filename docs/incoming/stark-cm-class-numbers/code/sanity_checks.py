#!/usr/bin/env python3
"""
sanity_checks.py -- floating-point sanity checks of the formulas used in the paper (NOT part of any proof).

 1. Weil--Poitou explicit formula, as normalised in the paper, for Q, Q(i), Q(sqrt 5) (Gaussian test function).
 2. The same formula for the exponential test function F(x) = exp(-eta |x|): it must reduce to the classical
    identity   int_0^oo (1-e^{-eta x}) e^{x/2}/sinh(x) dx = pi/2 + gamma + log 8 + psi((2 eta + 1)/4).
 3. Zero-side inequality of Proposition 3.3 on cyclotomic fields Q(zeta_p) (h^- known), with exact prime terms.
 4. Field-side inequality (explicit formula for k = Q(zeta_p)^+) for the test functions of a data set.
 5. Unconditional constant: kappa(1/cosh(x/2)) = log(4 pi) + 1 + gamma (Serre's constant).
 6. Master inequality on cyclotomic fields for the per-degree data sets.
 7. Kernel inequality on the line Re(rho) = theta0 and, at random points, in the half-plane to its left.
 8. Independent floating-point recomputation of the constants C and B of the threshold data sets.
"""
import json, math, sys
import numpy as np
from mpmath import mp, mpf, quad, exp, sinh, cosh, log, pi, euler, sqrt, zetazero, digamma
from scipy import special, integrate
from sympy import primerange, n_order, legendre_symbol
mp.dps = 25

def check1():
    print("1. Weil--Poitou formula (residual should be ~0):")
    def W(q, F):
        lq = log(q); t = mpf(0); m = 1
        while True:
            term = lq*mpf(q)**(-mpf(m)/2)*F(m*lq)
            if term < mpf(10)**(-30): break
            t += term; m += 1
        return t
    y = mpf('2.5'); F = lambda x: exp(-(x/y)**2)
    Is = quad(lambda x: (1-F(x))/(2*sinh(x/2)), [0, 1, y, 5*y, 80]); Ic = quad(lambda x: (1-F(x))/(2*cosh(x/2)), [0, 1, y, 5*y, 80])
    E = 4*quad(lambda x: F(x)*cosh(x/2), [0, y, 60])
    def psum(typ, P=3*10**5):
        s = mpf(0)
        for p in primerange(2, P):
            t = typ(p)
            s += 2*W(p, F) if t == 's' else (W(p*p, F) if t == 'i' else W(p, F))
        return s
    tQ = lambda p: 'r'      # one prime of norm p
    ti = lambda p: 'r' if p == 2 else ('s' if p % 4 == 1 else 'i')
    t5 = lambda p: 'r' if p == 5 else ('i' if p == 2 else ('s' if legendre_symbol(5, p) == 1 else 'i'))
    zsum = 2*sum(y*sqrt(pi)*exp(-(y*zetazero(k).imag)**2/4) for k in range(1, 4))
    print("   Q       :", mp.nstr(pi/2 + euler + log(8*pi) - Is - Ic - E + zsum + 2*psum(tQ) - 0, 5))
    print("   Q(i)    :", mp.nstr(2*(euler + log(8*pi)) - 2*Is - E + 2*psum(ti) - log(4), 5))
    print("   Q(sqrt5):", mp.nstr(pi + 2*(euler + log(8*pi)) - 2*Is - 2*Ic - E + 2*psum(t5) - log(5), 5))

def check2():
    print("2. exponential test function (difference should be ~0):")
    for eta in (mpf('0.55'), mpf('1.5'), mpf('3')):
        I = quad(lambda x: (1-exp(-eta*x))*exp(x/2)/sinh(x), [0, 1, 10, 100])
        print("   eta =", eta, ":", mp.nstr(I - (pi/2 + euler + log(8) + digamma((2*eta+1)/4)), 5))

HM = {23:3, 29:8, 31:9, 37:37, 41:121, 43:211, 47:695, 53:4889, 59:41241, 61:76301, 67:853513, 71:3882809,
      97:411322824001, 101:3547404378125}
PR = list(primerange(2, 10**6))
def cyclo_primes(p):
    """primes of k = Q(zeta_p)^+ : list of (log N, multiplicity, chi) with chi = +1 split, -1 inert in K = Q(zeta_p)"""
    out = []
    for l in PR:
        if l == p: continue
        f = n_order(l, p)
        if f % 2 == 0: lq, cnt, chi = (f//2)*math.log(l), (p-1)//f, -1
        else:          lq, cnt, chi = f*math.log(l), (p-1)//(2*f), 1
        if lq < 60: out.append((lq, cnt, chi))
    return out

def check3(ds):
    print("3. zero-side inequality on Q(zeta_p): log h^- versus the lower bound of Proposition 3.3 (data set %s)" % ds['name'])
    fr = lambda s: float(eval(s)) if '/' in s else float(s)
    u = [(float(s), fr(w)) for s, w in ds['u']]; c = [(float(s), fr(w)) for s, w in ds['c']]
    for p, h in HM.items():
        n = (p-1)//2; A = 0.5*((p-2) - (p-3)/2)*math.log(p)
        coef = sum(s*w for s, w in u) - sum(w for _, w in c)
        g = sum(w*(-((s+1)/2)*math.log(math.pi) + special.gammaln((s+1)/2)) for s, w in u) \
          + sum(w*0.5*(math.log(math.pi) - special.digamma((s+1)/2)) for s, w in c)
        tot = 0.0
        for lq, cnt, chi in cyclo_primes(p):
            tot += cnt*(sum(-w*math.log1p(-chi*math.exp(-s*lq)) for s, w in u) + sum(w*chi*lq/(math.exp(min(s*lq, 700.0)) - chi) for s, w in c))
        low = math.log(2*p) - n*math.log(2) + coef*A + n*g + tot
        print(f"   p={p:4d}: log h^- = {math.log(h):8.4f} >= {low:8.4f}   (slack {math.log(h)-low:7.4f})")
        assert math.log(h) >= low

def check4(ds, theta0):
    print("4. field-side inequality for k = Q(zeta_p)^+ : (1/2) log d_k  >=  (n/2) kappa(F) - E(F)/2 + sum_P W_F(NP)")
    b0 = theta0 - 0.5
    def odl(v): return ((1-v)*math.cos(math.pi*v) + math.sin(math.pi*v)/math.pi) if v < 1 else 0.0
    for kind, par, w in ds['fam'][:4]:
        y = float(par)
        H = {'g': lambda x: math.exp(-(x/y)**2), 'e': lambda x: math.exp(-y*x), 'o': lambda x: odl(x/y)}[kind]
        F = lambda x: H(x)/math.cosh(min(b0*x, 300))
        I = sum(integrate.quad(lambda x: (1-F(x))*math.exp(x/2)/math.sinh(x), a, b, limit=400)[0] for a, b in [(1e-9, 1), (1, 30), (30, 600)])
        kap = math.pi/2 + 0.5772156649015329 + math.log(8*math.pi) - I
        up = y if kind == 'o' else 600
        E = 4*integrate.quad(lambda x: F(x)*math.cosh(min(x/2, 300)) if x < 600 else 0.0, 0, up, limit=2000)[0]
        for p in (23, 47, 101):
            n = (p-1)//2; half_logd = 0.5*((p-3)/2)*math.log(p)
            S = 0.0
            for lq, cnt, chi in cyclo_primes(p):
                S += cnt*sum(lq*math.exp(-m*lq/2)*F(m*lq) for m in range(1, 60) if m*lq < 600)
            S += sum(math.log(p)*math.exp(-m*math.log(p)/2)*F(m*math.log(p)) for m in range(1, 60))      # the ramified prime
            rhs = n*kap/2 - E/2 + S
            print(f"   F={kind}({par}), p={p:3d}: {half_logd:9.4f} >= {rhs:9.4f}")
            assert half_logd >= rhs

def check5():
    I = quad(lambda x: (1-1/cosh(x/2))*exp(x/2)/sinh(x), [0, 1, 10, 100])
    print("5. kappa(sech(x/2)) - (log(4 pi)+1+gamma) =", mp.nstr(pi/2 + euler + log(8*pi) - I - (log(4*pi) + 1 + euler), 5))

def check6(res, tag):
    print("6. master inequality on Q(zeta_p) for the per-degree data sets (%s):  log h^- >= log(2p) + (tau/4) log d_K + n C - B" % tag)
    for p, h in HM.items():
        n = (p-1)//2; name = f"{tag}d{n}"
        if name not in res['results']: continue
        r = res['results'][name]; logd = (p-2)*math.log(p)
        low = math.log(2*p) + r['tau']/4*logd + n*r['C'] - r['B']
        print(f"   p={p:4d} (n={n:2d}): log h^- = {math.log(h):8.4f} >= {low:8.4f}")
        assert math.log(h) >= low

def check7(ds, theta0, tag):
    """kernel inequality on the line, and the conclusion of the maximum principle at random points"""
    fr = lambda s: float(eval(s)) if '/' in s else float(s)
    u = [(float(s), fr(w)) for s, w in ds['u']]; c = [(float(s), fr(w)) for s, w in ds['c']]
    def D(rho):
        return sum(w*(1/(s - rho)).real for s, w in c) - sum(w*math.log(abs((s - rho)/(1 - rho))) for s, w in u)
    worst = min(D(complex(theta0, g)) for g in np.concatenate([[0.0], np.logspace(-6, 4, 20001)]))
    rng = np.random.default_rng(0)
    worst2 = min(D(complex(theta0 - abs(rng.standard_cauchy())*rng.choice([0.01, 0.3, 3]), rng.standard_cauchy()*rng.choice([0.05, 1, 30]))) for _ in range(20000))
    print(f"7. kernel inequality ({tag}): min of D on the line Re(rho)=theta0: {worst:.3e};  min of D at 20000 random points with Re(rho)<theta0: {worst2:.3e}")
    assert worst > 0 and worst2 > 0

def check8(ds, theta0, res, tag):
    """independent floating-point recomputation of C and B (plain quadrature; all primes below 2*10^6, no covering argument)"""
    fr = lambda s: float(eval(s)) if '/' in s else float(s)
    b0 = theta0 - 0.5
    u = [(float(s), fr(w)) for s, w in ds['u']]; c = [(float(s), fr(w)) for s, w in ds['c']]
    def odl(v): return np.where(v < 1, (1-v)*np.cos(np.pi*v) + np.sin(np.pi*v)/np.pi, 0.0)
    kap = 0.0; B = 0.0; Fs = []
    for kind, par, w in ds['fam']:
        y = float(par); w = fr(w)
        H = {'g': lambda x, y=y: np.exp(-(x/y)**2), 'e': lambda x, y=y: np.exp(-y*x), 'o': lambda x, y=y: odl(x/y)}[kind]
        F = lambda x, H=H: H(x)/np.cosh(np.minimum(b0*x, 300))
        I = sum(integrate.quad(lambda x: (1-float(F(x)))*math.exp(x/2)/math.sinh(x), a, b, limit=400)[0] for a, b in [(1e-9, 1), (1, 30), (30, 600)])
        up = y if kind == 'o' else 600
        E = 4*integrate.quad(lambda x: float(F(x))*math.cosh(x/2), 0, up, limit=2000)[0]
        kap += w*(math.pi/2 + 0.5772156649015329 + math.log(8*math.pi) - I); B += w*E/2; Fs.append((F, w))
    g = sum(w*(-((s+1)/2)*math.log(math.pi) + special.gammaln((s+1)/2)) for s, w in u) + sum(w*0.5*(math.log(math.pi) - special.digamma((s+1)/2)) for s, w in c)
    P = np.array(list(primerange(2, 2*10**6)), float); LP = np.log(P); best = np.zeros_like(LP)
    for f in range(1, 13):
        x = f*LP
        pen = sum(w*np.log1p(np.exp(-s*x)) for s, w in u) + sum(w*x/(np.exp(np.minimum(s*x, 700)) + 1) for s, w in c)
        gain = sum(w*sum(x*np.exp(-m*x/2)*F(m*x) for m in range(1, 40)) for F, w in Fs)
        best = np.maximum(best, np.maximum(0, pen - gain)/f)
    C = kap/2 + g - math.log(2) - best.sum()
    print(f"8. independent floating-point values ({tag}): C ~ {C:.6f} (certified C >= {res['C']:.6f}),  B ~ {B:.6f} (certified B <= {res['B']:.6f})")
    assert C >= res['C'] - 1e-6 and C - res['C'] < 1e-3 and B <= res['B'] + 1e-6 and res['B'] - B < 1e-3

if __name__ == "__main__":
    check1(); check2(); check5()
    for fn, th in (("results_rh.json", 0.5), ("results_qrh.json", 31/32)):
        try: res = json.load(open(fn))
        except FileNotFoundError: continue
        name = [k for k in res['datasets'] if k.endswith('thr')][0]
        check3(res['datasets'][name]); check4(res['datasets'][name], th); check6(res, name[0])
        check7(res['datasets'][name], th, name); check8(res['datasets'][name], th, res['results'][name], name)
    print("all sanity checks passed")
