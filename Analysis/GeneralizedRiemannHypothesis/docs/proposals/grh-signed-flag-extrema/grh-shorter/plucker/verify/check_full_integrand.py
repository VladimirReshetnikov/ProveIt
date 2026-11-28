"""Exact finite checks of the normalized off-orbit integrand maximum.

Requires SymPy. All matrix entries are exact complex rationals or exact radicals.
This calculation uses determinants of the actual compressed forms.
"""
from dataclasses import dataclass
from itertools import product
from random import Random

from sympy import I, Matrix, Rational as Q, S, diag, eye, prod, simplify, sqrt

@dataclass(frozen=True)
class Datum:
    signs: tuple
    gaps: tuple
    diagonal: tuple

def cut_bound(delta, ratio):
    """Maximum and attaining signed determinant magnitude."""
    if delta == 1:
        return (2/(1+ratio))**2, S.Zero
    if delta == 2 and ratio > 3:
        return 32/(27*(ratio-1)*(ratio+1)**2), (1+ratio)/(2*(ratio-1))
    return ratio**(-delta-1), S.One

def givens(n, j, k, c, s, phase):
    u = eye(n)
    u[j,j] = u[k,k] = c
    u[j,k] = s*phase
    u[k,j] = -s*phase.conjugate()
    return u

def spectral_data(datum):
    cuts = []
    for j,delta in enumerate(datum.gaps):
        if datum.signs[j] != datum.signs[j+1]:
            bound,t = cut_bound(delta,Q(datum.diagonal[j+1],datum.diagonal[j]))
            cuts.append((bound,j,t))
    return cuts

def evaluate(datum,u):
    n = len(datum.signs)
    assert (u.H*u-eye(n)).applyfunc(simplify).is_zero_matrix
    h = u.H*diag(*datum.signs)*u
    g = u.H*diag(*datum.diagonal)*u
    inside = True
    value = S.One
    for j,delta in enumerate(datum.gaps):
        t = simplify(h[:j+1,:j+1].det())
        ratio = simplify(g[:j+1,:j+1].det()/prod(datum.diagonal[:j+1]))
        assert t.is_real and -1 <= t <= 1 and ratio >= 1
        inside = inside and bool(t*prod(datum.signs[:j+1]) > 0)
        value *= abs(t)**(delta-1)/ratio**(delta+1)
    return inside,simplify(value)

def main():
    rng = Random(1729)
    data = [Datum((1,-1),(delta,),(1,r))
            for delta,r in product((1,2,3,5),(1,2,3,5,11))]
    data += [Datum((1,1,-1),(1,3),(1,2,8)),
             Datum((1,-1,1),(2,5),(2,10,11)),
             Datum((-1,1,1,-1),(3,1,2),(1,2,6,30)),
             Datum((1,-1,1,-1),(1,2,3),(1,3,12,24)),
             Datum((1,1,1),(1,4),(1,3,12))]
    tested = inside_n = outside_n = attainments = 0
    for datum in data:
        n = len(datum.signs)
        cuts = spectral_data(datum)
        global_bound = max((b for b,_,_ in cuts),default=None)
        for b,j,t in cuts:
            u = givens(n,j,j+1,sqrt((1-t)/2),sqrt((1+t)/2),I)
            inside,value = evaluate(datum,u)
            assert not inside and value == b
            attainments += 1
        if cuts:
            b,j,t = max(cuts)
            assert evaluate(datum,givens(n,j,j+1,sqrt((1-t)/2),sqrt((1+t)/2),S.One))[1] == global_bound
        for _ in range(10):
            u = eye(n)
            for _ in range(n+1):
                c,s = rng.choice([(Q(3,5),Q(4,5)), (Q(5,13),Q(12,13)),(S.Zero,S.One)])
                j,k = sorted(rng.sample(range(n),2))
                phase = rng.choice((I,S.One,(3+4*I)/5))
                u = (u*givens(n,j,k,c,s,phase)).applyfunc(simplify)
            inside,value = evaluate(datum,u)
            tested += 1
            if inside:
                inside_n += 1
            else:
                outside_n += 1
                assert global_bound is not None and value <= global_bound
    print(f'{len(data)} spectra/sign patterns, {tested} exact matrices ({outside_n} outside, {inside_n} inside).')
    print(f'Exact two-coordinate equality witnesses for {attainments} cuts.')
    print('Checked gaps 1 and 2, ratios on both sides of 3, ties, larger gaps, interior and neutral maximizers, and the definite case.')
if __name__ == '__main__':
    main()
