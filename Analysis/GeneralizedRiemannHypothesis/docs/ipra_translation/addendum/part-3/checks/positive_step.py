"""Exact clocks for the finite positive-continuation lemma in horizon.tex."""
from fractions import Fraction
from math import ceil
from disk_bounds import ell


def step_budget(width, bound, desired_bits, minimum_cutoff):
    assert width > 0 and bound >= 1 and desired_bits >= 1 and minimum_cutoff >= 0
    inner = width / 8
    propagation = desired_bits
    for _ in range(9):
        propagation = 2*propagation + ell(5*(bound+1)) + 5
    cutoff = max(minimum_cutoff, 1, ceil((propagation+ell(bound+1)+3)/inner))
    order = ceil(8*width*cutoff) + ell(bound+1)+4
    input_bits = max(propagation+3, 4*(order+1)+3)
    return input_bits, cutoff, order, propagation


def backwards(width, bound, steps, bits):
    cutoff = 1
    for _ in range(steps):
        bits, cutoff, _, _ = step_budget(width, bound, bits, cutoff)
    return bits, cutoff


def check():
    cases = 0
    for width in [Fraction(1, 80), Fraction(1, 8), Fraction(2, 7)]:
        for bound in [1, 3, 100]:
            for bits in [1, 7, 30]:
                p, cutoff, order, t = step_budget(width, bound, bits, 10)
                assert p >= 3*(order+1) + 3   # controls sum of 8^j coefficient errors
                assert order >= 8*width*cutoff + ell(bound+1) + 4
                assert (width/8)*cutoff >= t + ell(bound+1) + 3
                cases += 1
    p, cutoff = backwards(Fraction(1,32), 100, 4, 20)
    print(f'PASS {cases} exact positive-step clocks. Four steps at w=1/32, B=100, target 20 bits: input accuracy {p} bits and minimum incoming cutoff {cutoff}.')


if __name__ == '__main__':
    check()
