"""
verify_identities.py -- exact (symbolic / rational) checks of every algebraic
identity used in the paper.  Exits with status 0 only if all checks pass.
"""
from fractions import Fraction
import itertools
import random
import sys

import sympy as sp

from mmsum import omega_exact

ok = True


def check(name, cond):
    global ok
    print(("PASS  " if cond else "FAIL  ") + name)
    ok = ok and bool(cond)


x, y, z, lam = sp.symbols("x y z lambda", positive=True)
s = x * y + y * z + z * x

# (I1)  s^2 = ((x+y)z - xy)^2 + 4xyz(x+y)          [eq. (2.3) of the paper]
check("I1  sigma^2 = ((x+y)z-xy)^2 + 4xyz(x+y)",
      sp.expand(s**2 - (((x + y) * z - x * y) ** 2 + 4 * x * y * z * (x + y))) == 0)

# (I2)  x+y + ((x+y)z-xy)^2/(4xyz) = s^2/(4xyz)     [sorted form = symmetric form]
check("I2  sorted closed form equals sigma^2/(4xyz)",
      sp.simplify(x + y + ((x + y) * z - x * y) ** 2 / (4 * x * y * z) - s**2 / (4 * x * y * z)) == 0)

# (I3)  with lambda = s^2/(4xyz):  lambda - (x+y) = (s-2xy)^2/(4xyz), and cyclically
L = s**2 / (4 * x * y * z)
for (c, m, nm) in [(x + y, x * y, "AB"), (y + z, y * z, "BC"), (z + x, z * x, "CA")]:
    check(f"I3  lambda - c_{nm} = (sigma - 2*prod)^2/(4xyz)",
          sp.simplify(L - c - (s - 2 * m) ** 2 / (4 * x * y * z)) == 0)

# (I4)  the three square roots add up to sqrt(lambda):  (3s - 2s)/(2 sqrt(xyz)) = s/(2 sqrt(xyz))
check("I4  sum of (sigma-2xy) over the three legs equals sigma",
      sp.expand((s - 2 * x * y) + (s - 2 * y * z) + (s - 2 * z * x) - s) == 0)

# (I5)  non-triangle regime:  sqrt(x-z)+sqrt(y-z) >= sqrt(x+y)  <=>  xy >= (x+y)z
#       via  (x-z)(y-z) - z^2 = xy - (x+y)z
check("I5  (x-z)(y-z) - z^2 = xy - (x+y)z",
      sp.expand((x - z) * (y - z) - z**2 - (x * y - (x + y) * z)) == 0)

# (I6)  triangle with sides p,q,r = 1/x,1/y,1/z:  (p+q+r)^2/(4pqr) = s^2/(4xyz)
p, q, r = 1 / x, 1 / y, 1 / z
check("I6  (p+q+r)^2/(4pqr) = sigma^2/(4xyz)",
      sp.simplify((p + q + r) ** 2 / (4 * p * q * r) - L) == 0)

# (I7)  closed forms of Corollary 2.4
k = sp.symbols("kappa", positive=True)
check("I7a omega(1,1,kappa) = 1 + kappa + 1/(4 kappa) = (1+2kappa)^2/(4kappa)",
      sp.simplify(L.subs({x: 1, y: 1, z: k}) - (1 + k + 1 / (4 * k))) == 0
      and sp.simplify((1 + 2 * k) ** 2 / (4 * k) - (1 + k + 1 / (4 * k))) == 0)
check("I7b omega(kappa,1,kappa) = (1+kappa/2)^2",
      sp.simplify(L.subs({x: k, y: 1, z: k}) - (1 + k / 2) ** 2) == 0)
check("I7c omega(1,1,1) = 9/4", L.subs({x: 1, y: 1, z: 1}) == sp.Rational(9, 4))
mu = sp.symbols("mu", positive=True)
sol = sp.solve(sp.Eq(1 + mu + 1 / (4 * mu), 1 + 2 * mu), mu)
check("I7d Zwick's equation omega(1,mu,1) = 1+2mu has the solution mu = 1/2", sol == [sp.Rational(1, 2)])

# (I8)  D on the surface: a_i = kappa/w_i with sum w = 1 gives eta = kappa and D = kappa(sum 1/w_i - 1)
w1, w2, w3, kap = sp.symbols("w1 w2 w3 kappa_", positive=True)
a = [kap / w1, kap / w2, kap / w3]
eta = 1 / sum(1 / ai for ai in a)
check("I8  eta(kappa/w) = kappa/(w1+w2+w3)", sp.simplify(eta - kap / (w1 + w2 + w3)) == 0)

# (I9)  recovering u > 0 from w in the open simplex:  x = (c_AB + c_CA - c_BC)/2
#       with c_i = 1 - w_i^2;   1 + w2^2 - w1^2 - w3^2 > 0 because w1^2 + w3^2 <= (1-w2)^2 < 1
check("I9  (w1+w3)^2 - w1^2 - w3^2 = 2 w1 w3 >= 0",
      sp.expand((w1 + w3) ** 2 - w1**2 - w3**2 - 2 * w1 * w3) == 0)

# (I10) rational spot checks of sorted form against the symmetric description
random.seed(1)
good = True
for _ in range(20000):
    X, Y, Z = (Fraction(random.randint(1, 60), random.randint(1, 60)) for _ in range(3))
    val = omega_exact(X, Y, Z)
    P, Q, R = 1 / X, 1 / Y, 1 / Z
    if P <= Q + R and Q <= P + R and R <= P + Q:
        S = X * Y + Y * Z + Z * X
        good &= (val == S * S / (4 * X * Y * Z))
    else:
        good &= (val == max(X + Y, Y + Z, Z + X))
    # symmetry under all permutations
    good &= all(omega_exact(*perm) == val for perm in itertools.permutations((X, Y, Z)))
    # homogeneity
    T = Fraction(random.randint(1, 9), random.randint(1, 9))
    good &= (omega_exact(T * X, T * Y, T * Z) == T * val)
check("I10 20000 exact rational checks: sorted form = symmetric form; symmetry; homogeneity", good)

# (I11) exact values quoted in the paper
check("I11a omega(1,1,2) = 25/8", omega_exact(Fraction(1), Fraction(1), Fraction(2)) == Fraction(25, 8))
check("I11b omega(1,2,2) = 4 (degenerate triangle)", omega_exact(Fraction(1), Fraction(2), Fraction(2)) == 4)
check("I11c omega(2,2,2) = 9/2", omega_exact(Fraction(2), Fraction(2), Fraction(2)) == Fraction(9, 2))
check("I11d omega(1,1,1/2) = 2 and omega(1,1,3/4) = 25/12",
      omega_exact(Fraction(1), Fraction(1), Fraction(1, 2)) == 2
      and omega_exact(Fraction(1), Fraction(1), Fraction(3, 4)) == Fraction(25, 12))

print()
print("ALL IDENTITY CHECKS PASSED" if ok else "SOME CHECKS FAILED")
sys.exit(0 if ok else 1)
