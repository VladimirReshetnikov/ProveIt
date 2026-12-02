#!/usr/bin/env python3
"""
certify.py -- rigorous (ball-arithmetic) certification of the constants in the master inequality

    log h^-_K  >=  log(Q_K w_K) + (tau/4) log d_K + C n - B                       (*)

of the paper "Stark's class number conjecture for CM fields".  All real numbers are Arb balls
(python-flint); every comparison is a certified comparison of balls, and every quantity that enters
C is rounded in the unfavourable direction.

A data set consists of
    theta0          zeros of zeta_K and zeta_k are assumed to satisfy Re(rho) <= theta0   (b0 = theta0-1/2)
    u = [(s_i,u_i)] points and weights for log Lambda          (sum u_i = 1, u_i >= 0, s_i > 1)
    c = [(s_j,c_j)] points and weights for Lambda'/Lambda      (c_j >= 0, s_j > 1)
    fam = [(kind, parameter, omega)]  test functions F = H/cosh(b0 x), omega >= 0, with
          kind 'g':  H(x) = exp(-(x/y)^2)
          kind 'o':  H(x) = f(|x|/y), f(v) = (1-v) cos(pi v) + sin(pi v)/pi on [0,1], 0 beyond
          kind 'e':  H(x) = exp(-eta |x|)
What is certified (notation of the paper):
  (K)  the kernel inequality, for all b = 1-beta in [1-theta0, theta0] and all t >= 0;
  kappa(F) from below, E(F) from above, for every test function;
  beta_p for all primes (exactly up to P1, by a covering argument on (P1, e^L], by a tail bound beyond);
  tau, C (lower bound), B (upper bound).
"""
import sys, math, time, json
from flint import arb, acb, ctx
ctx.prec = 90

def R(x):
    """exact rational/decimal -> ball"""
    if isinstance(x, arb): return x
    if isinstance(x, int): return arb(x)
    if isinstance(x, str):
        if '/' in x:
            a, b = x.split('/'); return arb(int(a))/arb(int(b))
        return arb(x)
    raise TypeError(x)

def QQ(x):
    """exact rational from a string 'a/b' or a decimal string"""
    from fractions import Fraction
    x = str(x)
    if '/' in x:
        p, q = x.split('/'); return Fraction(int(p), int(q))
    return Fraction(x)

def lo(x): return x.lower()
def hi(x): return x.upper()
PI = arb.pi(); EUL = arb.const_euler()
RS = arb("1.25506")           # pi(x) < 1.25506 x/log x for x > 1  (Rosser--Schoenfeld 1962, (3.6))

# ----------------------------------------------------------------------------------------- test functions
def odl_real(v):
    """f(v) for a ball 0 <= v; valid enclosure when v < 1 certainly, else the enclosure [0, f(lower)]"""
    if v < 1:
        return (1 - v)*(PI*v).cos() + (PI*v).sin()/PI
    if v >= 1:
        return arb(0)
    vl = lo(v)
    top = (1 - vl)*(PI*vl).cos() + (PI*vl).sin()/PI if vl < 1 else arb(0)
    return arb(0).union(top)            # f is decreasing and >= 0 on [0,1]

class TestFn:
    def __init__(self, kind, par, b0):
        self.kind, self.par, self.b0 = kind, R(par), b0
    def H(self, x):
        if self.kind == 'g': return (-(x/self.par)**2).exp()
        if self.kind == 'e': return (-self.par*x).exp()
        if self.kind == 'o': return odl_real(x/self.par)
    def __call__(self, x):                       # x >= 0 ball
        return self.H(x)/(self.b0*x).cosh()
    def Hc(self, z):                             # complex-analytic branch (for integration)
        if self.kind == 'g': return (-(z/self.par)**2).exp()
        if self.kind == 'e': return (-self.par*z).exp()
        if self.kind == 'o':
            v = z/self.par; piv = acb(PI)*v
            return (1 - v)*piv.cos() + piv.sin()/acb(PI)
    def Fc(self, z):
        return self.Hc(z)/(acb(self.b0)*z).cosh()
    def near0(self, eps):
        """upper bound for int_0^eps (1-F(x)) e^{x/2}/sinh(x) dx, using sinh x >= x and
           1 - F(x) <= (1 - H(x)) + (b0 x)^2/2 ,  1-H(x) <= x^2/y^2 ('g'), <= pi^2 x^2/(2 y^2) ('o'), <= eta x ('e')"""
        e = (eps/2).exp()
        if self.kind == 'g': a2, a1 = 1/self.par**2, arb(0)
        if self.kind == 'o': a2, a1 = PI**2/(2*self.par**2), arb(0)
        if self.kind == 'e': a2, a1 = arb(0), self.par
        return e*(a1*eps + (a2 + self.b0**2/2)*eps**2/2)
    def kappa_lower(self):
        """kappa(F) = pi/2 + gamma + log(8 pi) - int_0^oo (1-F(x)) e^{x/2}/sinh(x) dx"""
        eps = arb("0.001")
        w = lambda z, a: (1 - self.Fc(z))*(z/2).exp()/z.sinh()
        X = self.par if self.kind == 'o' else arb(160)
        I = self.near0(eps) + integral(w, eps, X)
        v0 = (X/2).exp()                          # int_X^oo e^{x/2}/sinh x dx = pi - 2 atan(v0) + log((v0+1)/(v0-1))
        I += PI - 2*v0.atan() + ((v0 + 1)/(v0 - 1)).log()
        return PI/2 + EUL + (8*PI).log() - I
    def E_upper(self):
        """E(F) = 4 int_0^oo F(x) cosh(x/2) dx"""
        w = lambda z, a: 4*self.Fc(z)*(z/2).cosh()
        if self.kind == 'o':
            return integral(w, arb(0), self.par)
        if self.kind == 'g':
            # for x >= X:  F(x) cosh(x/2) <= 2 e^{-(x/y)^2 + (1/2-b0) x} <= 2 e^{-x (X/y^2 - (1/2-b0))}
            half = arb(1)/2 - self.b0
            X = self.par**2*half + 12*self.par + 40
            rate = X/self.par**2 - half
            assert rate > 0
            return integral(w, arb(0), X) + 8*(-X*rate).exp()/rate
        if self.kind == 'e':
            if (self.b0 - arb(1)/2).is_zero():    # F cosh(x/2) = e^{-eta x} exactly
                return 4/self.par
            rate = self.par + self.b0 - arb(1)/2  # F cosh(x/2) <= 2 e^{-(eta+b0-1/2) x}
            assert rate > 0
            X = 200/rate
            return integral(w, arb(0), X) + 8*(-X*rate).exp()/rate

def integral(f, a, b):
    r = acb.integral(f, acb(a), acb(b), rel_tol=arb(2)**(-60), abs_tol=arb(2)**(-70))
    return r.real

# ----------------------------------------------------------------------------------------- data set
class DataSet:
    def __init__(self, name, theta0, u, c, fam, bF=None, gshift=None):
        """bF: if given, the test functions are H/cosh(bF x) (admissible for every zero-free half-plane
               Re s > theta with theta - 1/2 <= bF); default bF = theta0 - 1/2.
           gshift: if given (delta_max), the Gamma-term g is evaluated with the points s_j replaced by
               s_j + delta_max in the digamma terms, which is a lower bound for g for every shift in [0, delta_max]."""
        self.name = name
        self.theta0 = R(theta0); self.b0 = R(bF) if bF is not None else self.theta0 - arb(1)/2
        self.gshift = R(gshift) if gshift is not None else arb(0)
        self.bFspec, self.gshiftspec = bF, gshift
        self.u = [(R(s), R(w)) for s, w in u]; self.c = [(R(s), R(w)) for s, w in c]
        self.fam = [(TestFn(k, p, self.b0), R(w)) for k, p, w in fam]
        self.famspec = fam; self.uspec = u; self.cspec = c; self.theta0spec = theta0
        # exact rational arithmetic for the two exact conditions of a data set:  sum u_i = 1  and  tau >= 0
        uq = [(QQ(s), QQ(w)) for s, w in u]; cq = [(QQ(s), QQ(w)) for s, w in c]; wq = [QQ(w) for _, _, w in fam]
        assert all(w >= 0 for _, w in uq) and all(w >= 0 for _, w in cq) and all(w >= 0 for w in wq)
        assert all(s > 1 for s, _ in uq) and all(s > 1 for s, _ in cq)
        assert sum(w for _, w in uq) == 1, "the weights u_i must sum to 1"
        self.tau_exact = sum(s*w for s, w in uq) - sum(w for _, w in cq) - sum(wq)
        assert self.tau_exact >= 0, "tau must be >= 0"
        self.coef = sum(s*w for s, w in self.u) - sum(w for _, w in self.c)
        self.tau = arb(self.tau_exact.numerator)/arb(self.tau_exact.denominator)
        self.g = sum(w*(-((s + 1)/2)*PI.log() + ((s + 1)/2).lgamma()) for s, w in self.u) \
               + sum(w*(PI.log() - ((s + self.gshift + 1)/2).digamma())/2 for s, w in self.c)
        self.smin = min([float(s.mid()) for s, _ in self.u] + [float(s.mid()) for s, _ in self.c])

    # ---- penalties and gains at a prime power q = exp(x) --------------------------------
    def pen(self, x):
        """pen(q) = sum_i u_i log(1+q^{-s_i}) + sum_j c_j log q/(q^{s_j}+1),  q = e^x"""
        t = arb(0)
        for s, w in self.u: t += w*((-s*x).exp()).log1p()
        for s, w in self.c: t += w*x/((s*x).exp() + 1)
        return t
    def gain(self, x, M):
        """lower bound for sum_l omega_l W_{F_l}(q): the terms m = 1..M of  sum_m log q q^{-m/2} F_l(m log q)"""
        t = arb(0)
        for F, w in self.fam:
            for m in range(1, M + 1):
                t += w*x*(-(m*x)/2).exp()*F(m*x)
        return t

    # ---- (K): kernel inequality ---------------------------------------------------------
    def check_kernel(self, T=10**7, verbose=True):
        """Certify the kernel inequality on the line Re(rho) = theta0, i.e. for b = 1 - theta0 and all t = gamma^2 >= 0:
              sum_i u_i (1/2) log( ((sig_i+b)^2+t)/(b^2+t) )  <  sum_j c_j (sig_j+b)/((sig_j+b)^2+t),      sig = s - 1.
           (By the maximum principle -- Lemma 3.2 of the paper -- this implies the inequality for every zero
           rho with Re(rho) <= theta0.)  Both sides are decreasing in t, so on [t1,t2] it suffices that
           RHS(t2) > LHS(t1); the half-line t >= T is handled by
              t*(1/2) log(1 + m/(b^2+t)) <= m/2     and     t*w/(w^2+t) >= w/(1 + w^2/T)."""
        b = 1 - self.theta0
        su = [(s - 1 + b, w) for s, w in self.u]; sc = [(s - 1 + b, w) for s, w in self.c]
        T = arb(T); b2 = b*b
        def lhs(t): return sum(w*((v*v + t)/(b2 + t)).log() for v, w in su)/2
        def rhs(t): return sum(w*v/(v*v + t) for v, w in sc)
        if not (sum(w*v/(1 + v*v/T) for v, w in sc) > sum(w*(v*v - b2) for v, w in su)/2):
            raise RuntimeError("kernel tail check failed")
        cuts = [arb(0)] + [arb(2)**k for k in range(-40, 24)] + [T]
        stack = [(cuts[i], cuts[i+1]) for i in range(len(cuts) - 1)]
        nbox = 0; minslack = None
        while stack:
            t1, t2 = stack.pop()
            l, r = lhs(t1), rhs(t2)
            if r > l:
                nbox += 1; continue
            if ((t2 - t1)/t2).abs_upper() < arb(10)**(-11):
                raise RuntimeError("kernel check failed near t=%s (b=%s)" % (t1, b))
            m = arb(((t1 + t2)/2).mid()); stack += [(t1, m), (m, t2)]
        if verbose: print(f"   (K) certified on the line Re(rho) = theta0 for all gamma: {nbox} intervals in t = gamma^2, plus t >= 1e7")
        return True

    # ---- prime sums ------------------------------------------------------------------------
    def beta_sum(self, primes, P1, L=150, h=arb("0.004"), verbose=True):
        """upper bound for sum_p beta_p."""
        S1 = arb(0); worst = None
        for p in primes:
            lp = arb(p).log()
            f0 = max(1, int(math.ceil(36.0/math.log(p))) - 1)      # p^(f0+1) >= e^36
            best = arb(0)
            for f in range(1, f0 + 1):
                x = f*lp
                M = max(1, min(40, int(60.0/(f*math.log(p))) + 1))
                nu = (self.pen(x) - self.gain(x, M))/f
                if not (nu < 0): best = best.max(nu.max(arb(0)))
            best = best.max(self.pen((f0 + 1)*lp)/(f0 + 1))
            S1 += arb(hi(best))
        # covering of (P1, e^L]: gain >= pen on every interval [x1, x2] of an adaptive partition
        x1 = arb(lo(arb(P1).log())); Larb = arb(L); nint = 0; step = arb(h)
        hmin = arb(h)/64
        while x1 < Larb:
            x2 = x1 + step
            g = arb(0)
            for F, w in self.fam: g += w*x1*(-x2/2).exp()*F(x2)
            pn = arb(0)
            for s, w in self.u: pn += w*(-s*x1).exp()
            for s, w in self.c: pn += w*x2*(-s*x1).exp()
            if g > pn:
                x1 = arb(x2.mid()); nint += 1
                step = arb((step*arb("1.3")).mid()).min(arb(1)/4)
            elif step > hmin:
                step = arb((step/2).mid())
            else:
                raise RuntimeError(f"covering fails at x in [{float(x1.mid()):.4f}, {float(x2.mid()):.4f}]")
        # squares and higher powers of primes p > P1:  sum_{p>P1} pen(p^2)/2 <= (1/2) int_{P1}^oo (...)
        P = arb(P1); lP = P.log(); S2 = arb(0)
        for s, w in self.u: S2 += w*P**(1 - 2*s)/(2*s - 1)
        for s, w in self.c: S2 += 2*w*P**(1 - 2*s)*(lP/(2*s - 1) + 1/(2*s - 1)**2)
        S2 = S2/2
        # primes p > e^L:  sum pen(p) <= RS * sum_i u_i s_i e^{L(1-s_i)}/((s_i-1) L) + RS * sum_j c_j s_j e^{L(1-s_j)}/(s_j-1)
        S3 = arb(0)
        for s, w in self.u: S3 += RS*w*s*(Larb*(1 - s)).exp()/((s - 1)*Larb)
        for s, w in self.c: S3 += RS*w*s*(Larb*(1 - s)).exp()/(s - 1)
        if verbose:
            print(f"   prime sums: S1 (p <= {P1}) <= {float(hi(S1)):.3e}; covering of (P1, e^{L}] in {nint} intervals; "
                  f"S2 <= {float(hi(S2)):.3e}; S3 <= {float(hi(S3)):.3e}")
        return S1 + S2 + S3

    def certify(self, primes, P1, verbose=True, L=150):
        t0 = time.time()
        if verbose:
            print(f"== data set {self.name}: theta0 = {self.theta0spec}" + (f", test functions H/cosh({self.bFspec} x), g with shift {self.gshiftspec}" if self.bFspec else ""))
            print(f"   coef = sum u s - sum c = {float(self.coef.mid()):.6f},  tau = {float(self.tau.mid()):.6f},  g = {float(self.g.mid()):.6f}")
        self.check_kernel(verbose=verbose)
        kap = arb(0); E = arb(0)
        for (F, w), spec in zip(self.fam, self.famspec):
            k = F.kappa_lower(); e = F.E_upper()
            if verbose: print(f"   F = {spec[0]}({spec[1]}), omega = {spec[2]}:  kappa >= {float(lo(k)):.6f},  E <= {float(hi(e)):.6f}")
            kap += w*arb(lo(k)); E += w*arb(hi(e))
        bs = self.beta_sum(primes, P1, L=L, verbose=verbose)
        C = kap/2 + self.g - arb(2).log() - bs
        B = E/2
        self.C, self.B = arb(lo(C)), arb(hi(B))
        if verbose:
            print(f"   RESULT: tau = {float(self.tau.mid()):.6f},  C >= {float(lo(C)):.6f},  B <= {float(hi(B)):.6f}   [{time.time()-t0:.0f}s]")
        return float(self.tau.mid()), float(lo(C)), float(hi(B))

def primes_upto(N):
    sieve = bytearray([1])*(N + 1); sieve[0:2] = b'\x00\x00'
    for i in range(2, int(N**0.5) + 1):
        if sieve[i]: sieve[i*i::i] = bytearray(len(sieve[i*i::i]))
    return [i for i in range(2, N + 1) if sieve[i]]
