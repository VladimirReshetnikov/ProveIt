"""Exact finite checks for the sine-power proof of the prime-window bounds.

Uses Python 3's standard library. Frequencies for the finite moment calculation
are measured in units pi/c. The transform representation and Cauchy estimates
are justified in the report, independently of the sample orders checked here.
"""
from fractions import Fraction as Q
from math import comb, factorial
import json


def sine_atoms(m):
    """Fourier coefficients of sin^(2m)(pi*u/(2c)) at j*pi/c."""
    return {j: (-1 if j % 2 else 1) * Q(comb(2*m, m+j), 4**m)
            for j in range(-m, m+1)}


def check_moments(m):
    atoms = sine_atoms(m)
    assert sum(abs(a) for a in atoms.values()) == 1
    assert max(map(abs, atoms)) == m
    for d in range(2*m):
        assert sum(j**d*a for j,a in atoms.items()) == 0
    first = sum(j**(2*m)*a for j,a in atoms.items())
    assert first == Q((-1)**m * factorial(2*m), 4**m)
    assert sum((-1 if j%2 else 1)*a for j,a in atoms.items()) == 1
    return {"power_parameter":m, "zero_moments":2*m, "frequency_radius_in_pi_over_c":m,
            "total_variation":1, "first_surviving_moment":str(first)}


def normalized_mass(eta, squared_phase_loss):
    # For |y|<=eta/2, |y/eta|<=1/2 gives sinc(y/eta)>=1-(1/2)^2/6.
    # On this segment 1-4*y^2>=1-eta^2, and cos^(2m)>=1-m*theta^2.
    sinc_lower = 1 - Q(1,2)**2/6
    assert sinc_lower == Q(23,24)
    mask_lower = 1-squared_phase_loss
    assert mask_lower >= Q(1,2)
    positive = eta * sinc_lower**4 * (1-eta**2) * mask_lower
    # Outside |y|<=1/2 integrate 4*eta^4/y^2 over the two tails.
    negative = 16*eta**4
    return positive-negative


def fixed_order(a):
    h = a + 1
    # Use one subwindow w = W/(2h) with c >= hw, exactly as in the report.
    # r = 1/sqrt(W), B <= sqrt(W), and R/r = O_h(W^(-1/2)).
    eta = Q(1,16)
    main = normalized_mass(eta, eta**2)
    assert main > Q(1,128)
    error_exp = Q(1,2) - h
    main_exp = 1 - a
    ratio_exp = error_exp - main_exp
    assert ratio_exp == Q(-3,2)
    return {"A":a, "h":h, "window_width_fraction":str(Q(1,2*h)),
            "local_mass_per_W_over_phi":str(Q(1,256*h)),
            "analytic_error_exponent":str(error_exp), "main_lower_bound_exponent":main_exp,
            "relative_error_exponent":str(ratio_exp)}


def partitioned_theorem():
    eta = Q(1,16)
    # Split upper W/2 into m windows of width w=W/(2m); at each center
    # c>=W/2, lambda=w/c<=1/m. On |y|<=eta/2, m*theta^2 is at most
    # m*(pi*eta/(4m))^2 <= eta^2/m <= eta^2.
    loss = eta**2
    main = normalized_mass(eta,loss)
    assert main >= Q(1,128)
    # Support R <= 4/(eta*w) + m*pi/c <= (128+2*pi)*m/W.
    # R/r <= 1/8 gives w >= 1/r since R >= 4/(eta*w) for the chosen
    # radius bound. With sup|H|<=2/r and variation <=65/64:
    variation = 1 + 4*eta**2
    prefactor = 2 * Q(8,7) * variation
    assert variation == Q(65,64)
    assert prefactor == Q(65,28) and prefactor < 3
    # The relative-to-w error is <= (65/28)*64^-m < 3*64^-m.
    # m=ceil(log(2q))+10 implies 2q <= exp(m-10) <= 3^(m-10).
    # Therefore 3072*q <= 1536*3^(m-10) < 64^m.
    assert 1536 < 64**10 and 3 < 64
    local = Q(1,128) - Q(1,1024)
    total = local/2  # the selected windows have total length W/2
    assert total == Q(7,2048) and total >= Q(1,1024)
    return {"eta":str(eta), "central_mask_lower_bound":str(1-loss),
            "computed_local_mass_fraction":str(main), "coarse_local_mass_fraction":"1/128",
            "variation_bound":str(variation), "support_radius_times_W_over_m_upper_bound":136,
            "error_fraction_of_w_upper_bound":str(prefactor)+" * 64^(-m)",
            "error_fraction_of_w_over_phi_upper_bound":"1/1024",
            "post_error_sum_fraction_of_W_over_phi":str(total),
            "stated_fraction_of_W_over_phi":"1/1024"}


if __name__ == '__main__':
    # Check the conservative constants displayed on page 4 as well.
    assert Q(3,8)*Q(1,16)*Q(23,24)**4 - 16*Q(1,16)**4 > Q(1,128)
    print(json.dumps({"finite_fourier_checks":[check_moments(m) for m in (1,2,3,7,11,14,19,32)],
                      "fixed_order_branch":[fixed_order(a) for a in (0,1,2,3,5,8,12)],
                      "partitioned_full_theorem":partitioned_theorem()},indent=2))
