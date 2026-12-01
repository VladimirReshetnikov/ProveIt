#!/usr/bin/env python3
"""Reproduce the entropy constants and exact binomial collision identities.

Python 3.11+; standard library only. The numerical root is illustrative,
not a premise in the theorem (existence/uniqueness follow analytically).
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction
from math import comb


def main():
    with localcontext() as ctx:
        ctx.prec = 80
        one, two = D(1), D(2)
        ln2 = two.ln()
        def z(q):
            return (-q*ln2).exp() + ((1-2*q)*ln2).exp()
        def F(q):
            return z(q).ln() + q - one
        def H(q):
            return -z(q).ln()/(q-one)
        lo, hi = D('1.6'), D('1.8')
        assert F(lo) < 0 < F(hi)
        for _ in range(220):
            mid = (lo+hi)/2
            if F(mid) < 0:
                lo = mid
            else:
                hi = mid
        root = (lo+hi)/2
        print('Nontrivial root q_* =', f'{root:.55f}')
        print('H_1 (ratio)         =', f'{(D(3)/2*ln2):.30f}')
        print('H_2 (ratio)         =', f'{(D(8)/3).ln():.30f}')
        print('H_2 (three digits)  =', f'{(D(16)/5).ln():.30f}')
        print('1/e                 =', f'{(-one).exp():.30f}')
        print('\nq          H_q                D_q = min(1,H_q)')
        for q in map(D, ('1.01','1.1','1.2','1.4','1.6','1.66','1.67','1.8','2')):
            h = H(q)
            print(f'{q:<10} {h:.15f}  {min(one,h):.15f}')
        # Exact identities and rational comparisons.  8/3 < e < 11/4
        # follow from the positive exponential series and a geometric tail bound.
        lower_e = sum((Fraction(1, __import__('math').factorial(j)) for j in range(5)), Fraction())
        # e = sum_{j=0}^4 1/j! + tail; tail <= (1/5!)/(1-1/6)
        upper_e = lower_e + Fraction(1,120) / (1-Fraction(1,6))
        assert Fraction(8,3) < lower_e < upper_e < Fraction(11,4)
        assert upper_e**2 < 8   # e^2 < 8 -> (3/2)log 2 > 1
        assert upper_e < Fraction(16,5)
        print('\nExact rational e-bounds:', lower_e, '< e <', upper_e)
        print('k  collision probability (exact)')
        previous = None
        for k in range(1,51):
            direct = sum((Fraction(comb(k,j), 2**k)**2 for j in range(k+1)), Fraction())
            formula = Fraction(comb(2*k,k),4**k)
            assert direct == formula
            if previous is not None:
                assert direct / previous == Fraction(2*k-1,2*k)
            previous = direct
            if k <= 8:
                print(k, direct)
        print('Exact identities checked for k=1,...,50.')
        print('All checks passed. This is not a formal proof checker.')

if __name__ == '__main__':
    main()
