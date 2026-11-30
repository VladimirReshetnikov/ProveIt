"""Check examples for the period-map and Mellin arguments. Python 3, standard library."""
from cmath import exp
from fractions import Fraction
from math import ceil, cos, gcd, pi, sqrt

def gaussian_theta(character, parity, u):
    """The omitted Gaussian tail is negligible at the sample arguments below."""
    modulus = len(character)
    nmax = ceil(12/u)
    return sqrt(u)*sum(
        character[n % modulus]*(n*u)**parity*exp(-pi*(n*u)**2)
        for n in range(1, nmax+1)
    )

def check_character(character, parity):
    modulus = len(character)
    tau = sum(a*exp(2j*pi*k/modulus) for k, a in enumerate(character))
    phase = (-1j)**parity * tau/sqrt(modulus)
    assert abs(abs(phase)-1) < 1.e-13
    errors = []
    for u in [0.14, 0.33, 0.5, 1., 1.7]:
        lhs = gaussian_theta(character, parity, u)
        rhs = phase*gaussian_theta([z.conjugate() for z in character],
                                   parity, 1/(modulus*u))
        errors.append(abs(lhs-rhs))
    assert max(errors) < 1.e-13
    return max(errors)

def check_splitting():
    # 18480 = 2^4 * 3 * 5 * 7 * 11. 9239 = 18480/2 - 1.
    Q, d = 18480, 9239
    assert (Q//2-1) == d and gcd(Q, d) == 1
    assert all(d % p for p in range(2, int(sqrt(d))+1))
    for p in [2, 3, 5, 7, 11]:
        assert pow(p, (d-1)//2, d) == 1

def check_window_signs():
    # rho = 3/4 + i/2 and B = 4. The normalized signed Mellin
    # coefficient of the upper and lower pole is 2*cos(n*w).
    from math import atan
    w = atan((1/2)/(4-3/4))
    block = ceil(2*pi/w)
    for start in range(500):
        assert max(cos(1.234+n*w) for n in range(start, start+block)) >= 0.5

def check_peak_factor():
    for B in [10, 11, 100]:
        assert Fraction(2*(4*B+1), B**19) < 1

if __name__ == "__main__":
    # Odd quartic modulo five (the generator 2 maps to i).
    err_odd = check_character([0j, 1, 1j, -1j, -1], 1)
    # Even quadratic modulo five.
    err_even = check_character([0j, 1, -1, -1, 1], 0)
    check_splitting()
    check_window_signs()
    check_peak_factor()
    print(f"Theta inversion maximum absolute residual, parity 0: {err_even:.3g}")
    print(f"Theta inversion maximum absolute residual, parity 1: {err_odd:.3g}")
    print("Splitting at all five primes of 18480 verified exactly.")
    print("Cosine blocks and the indicated peak constants passed their example checks.")
