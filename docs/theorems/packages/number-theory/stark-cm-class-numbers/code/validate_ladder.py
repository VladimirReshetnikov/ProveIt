#!/usr/bin/env python3
"""
validate_ladder.py -- numerical validation of the construction in the proof of Theorem 1.1 (Section 6).

From the uniform data set U (kernel certified on Re(rho) = 1 - b1, test functions H/cosh(x/2)) and a given
theta0 = 1 - b with b <= b1/2, build the explicit data set of Section 6:
   u-points unchanged;  c-points shifted by delta = b1 - b;  ladder points s_k = theta0 + a_k with weights c'_k;
   an extra test function exp(-eta|x|)/cosh(x/2) with weight mu = sum c'_k,  eta = a_1 - b,
and certify it DIRECTLY with certify.py (kernel inequality on Re(rho) = theta0, kappa, E, prime sums).
The certified (tau, C, B) must satisfy the bounds claimed in Theorem 1.1:
   tau >= tau_U - 2.16 b1,   C >= C_U,   B <= B_U + 4.59 b1/b.
Also certifies the two auxiliary constants used there:  kappa(sech(x/2)) >= 4.1  and  lambda(r) <= 1.08 on [2,4].
"""
import json, math, sys
from fractions import Fraction as Fr
from flint import arb, ctx
import certify as CF
ctx.prec = 200

res = json.load(open('results_uni128.json'))
name = sys.argv[1] if len(sys.argv) > 1 else 'U128_0.05'
U = res['datasets'][name]; RU = res['results'][name]
b1 = Fr(1, 128)
def frac(s): return Fr(s) if '/' not in s else Fr(int(s.split('/')[0]), int(s.split('/')[1]))

def ladder_dataset(b):
    """exact rational/real data for theta0 = 1 - b"""
    assert b <= b1/2
    m = int(math.floor(math.log2(float(b1/b)) + 1e-12)); assert m >= 1
    r = arb(b1.numerator*b.denominator)/arb(b1.denominator*b.numerator)   # b1/b
    r = (r.log()/m).exp()                                                   # ratio of the ladder, in [2,4)
    assert r > arb("1.999999") and r < 4
    theta0 = f"{b.denominator - b.numerator}/{b.denominator}"
    delta = b1 - b
    u = [(frac(s), frac(w)) for s, w in U['u']]
    c = [(frac(s) + delta, frac(w)) for s, w in U['c']]
    bb = arb(b.numerator)/arb(b.denominator)
    lad = []
    for k in range(1, m + 1):
        bk = bb*r**k
        ak = bk*((1 - r**(-2))/(2*r.log())).sqrt()
        ck = bk*((1 - r**(-2))*r.log()/2).sqrt()
        # enlarge c'_k slightly and take exact upper endpoints so that the two-point lemma holds with exact data
        lad.append((1 - bb + ak, ck*(1 + arb(10)**(-30))))
    eta = lad[0][0] - 1                       # = a_1 - b
    mu = sum(ck for _, ck in lad)
    return theta0, u, c, lad, eta, mu, m, r

class LadderSet(CF.DataSet):
    """DataSet whose points/weights are balls (the ladder data are irrational)"""
    def __init__(self, name, theta0, u, c, lad, fam, eta, mu):
        R = CF.R; arbq = lambda q: arb(q.numerator)/arb(q.denominator)
        self.name = name; self.theta0 = R(theta0); self.b0 = arb(1)/2
        self.gshift = arb(0); self.bFspec, self.gshiftspec, self.theta0spec = "1/2", None, theta0
        self.u = [(arbq(s), arbq(w)) for s, w in u]
        self.c = [(arbq(s), arbq(w)) for s, w in c] + [(arb(CF.lo(s)), arb(CF.hi(w))) for s, w in lad]
        # (lower endpoints for the ladder points and upper endpoints for their weights: exact numbers for which
        #  the kernel inequality is then certified directly, so no rounding issue arises)
        self.fam = [(CF.TestFn(k, p, self.b0), R(w)) for k, p, w in fam]
        etal = arb(CF.lo(eta)); self.fam.append((CF.TestFn('e', etal, self.b0), arb(CF.hi(mu))))
        self.famspec = list(fam) + [('e', float(etal.mid()), float(mu.mid()))]
        self.coef = sum(s*w for s, w in self.u) - sum(w for _, w in self.c)
        self.tau = self.coef - sum(w for _, w in self.fam)
        PI = CF.PI
        self.g = sum(w*(-((s + 1)/2)*PI.log() + ((s + 1)/2).lgamma()) for s, w in self.u) \
               + sum(w*(PI.log() - ((s + 1)/2).digamma())/2 for s, w in self.c)

if __name__ == "__main__":
    # auxiliary constants
    T = CF.TestFn('g', "1000000", arb(1)/2)       # H = exp(-(x/10^6)^2) ~ 1: kappa(H sech(x/2)) <= kappa(sech(x/2))
    print("kappa(exp(-(x/1e6)^2)/cosh(x/2)) >=", float(CF.lo(T.kappa_lower())), "  (Serre's constant log(4 pi)+1+gamma = %.6f)" % (math.log(4*math.pi) + 1 + 0.5772156649))
    worst = arb(0)
    N = 2000
    for i in range(N):                              # lambda(r) = sqrt((1-r^-2) log r/2) r/(r-1) on [2,4], interval evaluation
        r = arb(2) + (arb(2*i + 1)/N) + arb(0, 1)/N   # ball [2+2i/N, 2+2(i+1)/N]
        lam = ((1 - r**(-2))*r.log()/2).sqrt()*r/(r - 1)
        worst = worst.max(arb(CF.hi(lam)))
    print("sup of lambda(r) on [2,4] <=", float(CF.hi(worst)))
    assert worst < arb("1.08")
    primes = CF.primes_upto(30000)
    print("uniform data set", name, RU)
    for den in (256, 1024, 6000):
        b = Fr(1, den)
        theta0, u, c, lad, eta, mu, m, r = ladder_dataset(b)
        ds = LadderSet(f"ladder(theta0={theta0})", theta0, u, c, lad, U['fam'], eta, mu)
        L = int(40*den) if den > 100 else 3000
        tau, C, B = ds.certify(primes, 30000, verbose=False, L=max(3000, min(L, 400000)))
        claim_tau = RU['tau'] - 2.16*float(b1); claim_B = RU['B'] + 4.59*float(b1)/float(b)
        print(f"theta0 = {theta0}: ladder of {m} steps, ratio {float(r.mid()):.4f}, eta = {float(eta.mid()):.3e}, mu = {float(mu.mid()):.5f}")
        print(f"   certified directly: tau = {tau:.6f}, C >= {C:.6f}, B <= {B:.4f}")
        print(f"   Theorem 1.1 claims: tau >= {claim_tau:.6f}, C >= {RU['C']:.6f}, B <= {claim_B:.4f}")
        assert tau >= claim_tau and C >= RU['C'] - 1e-9 and B <= claim_B
    print("ladder construction validated")
