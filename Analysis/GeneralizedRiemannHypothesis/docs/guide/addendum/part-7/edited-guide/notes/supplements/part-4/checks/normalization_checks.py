"""Exact examples for the hook, ordinary derivatives, the rank cutoff, and ray resonance."""
from fractions import Fraction
from itertools import product
from math import comb, factorial


def row_times_matrix(row, matrix):
    return [sum(a*b for a,b in zip(row,col)) for col in zip(*matrix)]


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def vp_fact(n,p):
    result = 0
    while n:
        n //= p
        result += n
    return result


def main():
    D = [[1,0],[0,2]]
    C = [[2,0],[0,1]]
    H = 2
    z = [0,Fraction(1,2)]
    assert [row_times_matrix(row,D) for row in C] == [[H,0],[0,H]]
    for row in product(range(-5,6),repeat=2):
        assert dot(row_times_matrix(row,D),z).denominator == 1
    assert dot(row_times_matrix(C[1],D),z) == 1 and z[1].denominator == 2
    print('Hook example: all integral test vectors pair integrally, but the hook test fails at 2.')
    for n in range(1,13):
        for k in range(n+1):
            assert comb(n,k)*factorial(k)*factorial(n-k) == factorial(n)
    gain = 625*Fraction(5,24)-30
    assert gain == Fraction(2405,24) and vp_fact(625,5) == 156 and 0 < gain < 156
    print(f'Ordinary valuation 156; Hasse valuation 0; required local gain {gain}.')
    for x1,b,n in product(range(1,7),range(1,8),range(1,150)):
        missing = n//(2*x1*x1*b+1)
        assert missing*(2*x1*x1*b*b+b) <= n*b
    assert pow(3,9,13) == 1 and pow(2,9,13) == 5
    print('Finite completion budget and rank-two tame resonance examples passed.')


if __name__ == '__main__':
    main()
