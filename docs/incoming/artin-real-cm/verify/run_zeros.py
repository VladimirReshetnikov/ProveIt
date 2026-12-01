"""
Numerical illustrations for the paper (sanity checks, not proofs).  Requires the Python
package `cypari` (PARI/GP 2.15).  Run:  python3 run_zeros.py > zeros_output.txt
"""
import cypari, sys
pari = cypari.pari
pari.allocatemem(3*10**9)
pari('read("zeros.gp")')
T = 30
out = []
def rep(name, Lexpr, T=T):
    pari(f'LL = {Lexpr}')
    r = pari(f'report("{name}", LL, {T})')
    out.append(r); sys.stdout.flush()
# (a) even dihedral (S3), totally real cubic of discriminant 229: L = zeta_K/zeta  (Maass form, level 229, eigenvalue 1/4)
rep("S3 totally real cubic x^3-4x-1 (disc 229): zeta_K/zeta", "lfundiv(lfuncreate(x^3-4*x-1), 1)")
# (b) A4, totally real quartic of discriminant 163^2: 3-dimensional (monomial) representation
rep("A4 totally real quartic x^4-x^3-7x^2+2x+9 (disc 163^2): zeta_K/zeta", "lfundiv(lfuncreate(x^4-x^3-7*x^2+2*x+9), 1)")
# (c) SL(2,3): CM octic field K8 with quartic totally real subfield K4; zeta_K8/zeta_K4 = L(rho)L(rho-bar),
#     rho a 2-dimensional tetrahedral representation with rho(c) = -1 (NOT monomial).
print("   quartic subfield of the SL(2,3) octic: real roots of y^4+9y^3+23y^2+14y+1 =", pari('polsturm(y^4+9*y^3+23*y^2+14*y+1)'),
      " all negative:", pari('vecmax(real(polroots(y^4+9*y^3+23*y^2+14*y+1))) < 0'), flush=True)
rep("SL(2,3) CM octic x^8+9x^6+23x^4+14x^2+1: zeta_K8/zeta_K4 = L(rho)L(rhobar)",
    "lfundiv(lfuncreate(x^8+9*x^6+23*x^4+14*x^2+1), lfuncreate(y^4+9*y^3+23*y^2+14*y+1))", 20)
# (c') the rational 2-dimensional character "2" of SL(2,3): NOT monomial; by Example 3.3 of the paper
#      L(s,2) = L(s,xi_1) L(s,xi_2) / L(s,xi_3) with totally odd characters of totally real fields.
pari('P24 = nfsplitting(x^8+9*x^6+23*x^4+14*x^2+1); nf24 = nfinit(P24); gal24 = galoisinit(nf24); ct24 = galoischartable(gal24);')
pari('i24 = 0; for(j=1, #ct24[1], if(ct24[1][1,j]==2 && ct24[1][2,j]==1, i24=j));')
print("   SL(2,3): closure degree", pari('poldegree(P24)'), " character used:", pari('ct24[1][,i24]~'), flush=True)
rep("SL(2,3) degree-24 CM field: the non-monomial 2-dimensional representation", "lfunartin(nf24, gal24, ct24[1][,i24], ct24[2])", 20)
# (d) Q8: the 2-dimensional symplectic representation, CM field and Dedekind's totally real field
for nm, pol in [("Q8 CM octic x^8+24x^6+144x^4+288x^2+144", "x^8+24*x^6+144*x^4+288*x^2+144"),
                ("Q8 totally real octic (Dedekind) x^8-24x^6+144x^4-288x^2+144", "x^8-24*x^6+144*x^4-288*x^2+144")]:
    pari(f'nf8 = nfinit({pol}); gal8 = galoisinit(nf8); ct = galoischartable(gal8);')
    pari('idx = 0; for(j=1, #ct[1], if(ct[1][1,j]==2, idx=j));')
    rep(nm + ": 2-dim rep", "lfunartin(nf8, gal8, ct[1][,idx], ct[2])", 20)
# (e) class (II): zeta_{Q(2^(1/3))}/zeta = L(s, eta(6z)eta(18z)), weight one, CM by Q(sqrt(-3)) (odd dihedral)
rep("pure cubic field Q(2^(1/3)): zeta_K/zeta  [only Re s > 7/8 is covered by Theorem C]", "lfundiv(lfuncreate(x^3-2), 1)")
N = 3000
an = [int(a) for a in pari(f'lfunan(lfundiv(lfuncreate(x^3-2),1), {N})')]
# eta(6z) eta(18z) = q * prod (1-q^(6n)) (1-q^(18n))
c = [0]*(N+1); c[0] = 1
for m in list(range(6, N+1, 6)) + list(range(18, N+1, 18)):
    for k in range(N, m-1, -1):
        c[k] -= c[k-m]
eta = [0] + c[:N]          # shift by q
print("   eta(6z)eta(18z) coefficients agree with zeta_K/zeta for n <=", N, ":", eta[1:N+1] == an[:N])

# (f) Example 5.3: p = x^2 + x*y - 57*y^2  <=>  x^3 - 4x - 1 splits completely mod p   (p prime, p != 229)
def represented(p):
    # x^2 + x y - 57 y^2 = p  <=>  (2x+y)^2 - 229 y^2 = 4p ; the fundamental unit has norm -1, so +-p are equivalent
    for y in range(0, 4000):
        for s in (4*p, -4*p):
            t2 = 229*y*y + s
            if t2 >= 0:
                r = int(pari(f'sqrtint({t2})'))
                if r*r == t2 and (r - y) % 2 == 0: return True
    return False
bad = []
for p in [int(q) for q in pari('primes([2, 1500])')]:
    if p == 229: continue
    nroots = int(pari(f'#polrootsmod(x^3-4*x-1, {p})'))
    if (nroots == 3) != represented(p): bad.append(p)
print("   Example 5.3 check for primes p <= 1500: mismatches =", bad)
