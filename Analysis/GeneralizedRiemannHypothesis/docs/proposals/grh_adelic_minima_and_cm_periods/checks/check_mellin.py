"""Reproduce three numerical checks for the CM-period calculation.

Requires Python 3 and mpmath. These finite high-precision computations compare
independent expressions. The error thresholds are test tolerances.
"""
import mpmath as mp


def ewald_remainder(x, y, s, cutoff=6):
    """Remainder of the completed area-one Epstein zeta's Ewald expansion."""
    terms = []
    for m in range(-cutoff, cutoff + 1):
        for n in range(-cutoff, cutoff + 1):
            if m == n == 0:
                continue
            z = mp.pi * ((n + m * x) ** 2 + (m * y) ** 2) / y
            terms.append(mp.gammainc(s, z, mp.inf) / z**s
                         + z**(s - 1) * mp.gammainc(1 - s, z, mp.inf))
    return mp.fsum(terms)


def ewald_epstein(x, y, s):
    regular = ewald_remainder(x, y, s)
    return (mp.pi / y)**s / mp.gamma(s) * (1 / (s - 1) - 1 / s + regular)


def row_expansion(x, y, s, cutoff=21):
    """The integral is evaluated by its standard modified Bessel expression."""
    nu = s - mp.mpf("0.5")
    bfactor = mp.sqrt(mp.pi) * mp.gamma(nu) / mp.gamma(s) * y**(1 - 2*s)
    terms = []
    for m in range(1, cutoff + 1):
        for k in range(1, cutoff + 1):
            if m * k > cutoff:
                break
            a, b = m * y, mp.pi * k
            kernel = 2 * (b/a)**nu * mp.besselk(nu, 2*a*b)
            terms.append(mp.cos(2*mp.pi*k*m*x) * kernel)
    return (2*mp.zeta(2*s) + 2*bfactor*mp.zeta(2*s - 1)
            + 4*mp.sqrt(mp.pi)/mp.gamma(s)*mp.fsum(terms))


def logarithmic_product(x, y, cutoff=32):
    q = mp.exp(2 * mp.pi * mp.mpc(-y, x))
    return mp.fsum(mp.log(abs(1 - q**j)) for j in range(1, cutoff + 1))


def validate(kind, first, second, tol):
    error = abs(first - second) / max(1, abs(first), abs(second))
    print(f"{kind}: scaled error {mp.nstr(error, 5)}")
    assert error < tol


def main():
    mp.mp.dps = 36
    tol = mp.mpf("1e-23")
    for av, bv in [("0.8", "1.3"), ("1.5", "0.6")]:
        a, b = mp.mpf(av), mp.mpf(bv)
        integral = mp.quad(
            lambda t: mp.exp(-a*a*t - b*b/t) / mp.sqrt(t), [0, 1, mp.inf])
        validate("reciprocal Gaussian", integral,
                 mp.sqrt(mp.pi)/a * mp.exp(-2*a*b), tol)
    for xv, yv, sv, kv in [
            ("0.27", "0.72", "1.28", "0.61"),
            ("-0.36", "1.14", "1.81", "2.3")]:
        x, y, s, k = map(mp.mpf, (xv, yv, sv, kv))
        validate("full Epstein row sum", row_expansion(x, y, s),
                 ewald_epstein(x, y, s), tol)
        # F=(s-1) k^s times the area-one Epstein zeta. Dividing its right
        # derivative by pi*k, the split theta integral contributes H(1)-1.
        ewald_derivative = mp.log(mp.pi*k) + mp.euler - 1 + ewald_remainder(x, y, 1)
        proposed_derivative = (2*mp.euler - 2*mp.log(2) - mp.log(y)
                               + mp.log(k) + mp.pi*y/3
                               - 4*logarithmic_product(x, y))
        validate("normalized right derivative", ewald_derivative, proposed_derivative, tol)


if __name__ == "__main__":
    main()
