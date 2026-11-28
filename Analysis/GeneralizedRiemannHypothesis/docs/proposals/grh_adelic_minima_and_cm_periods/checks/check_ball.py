#!/usr/bin/env python3
"""Verify the round-ball diameters and residue injections over Q(i) in two dimensions."""
from fractions import Fraction as F
from itertools import product
from check_dyadic import ceil_log4, points_in_disc

def run():
    sets = points = 0
    centres = [(F(0),F(0)), (F(1,2),F(-2,5)), (F(-3,7),F(2,3))]
    for w1,w2 in [(1,1),(1,2),(2,3),(2,5),(3,7)]:
        for shear in [F(0),F(1,3),F(1,2)]:
            # On Gaussian-integer coordinates the form is
            # w1² |u+shear*v|² + w2² |v|². A first minimum lies on v=0.
            # For v a unit the best lift gives the displayed second minimum.
            # For a nonunit v != 0 the second summand alone is >= 2*w2².
            minima = [F(w1*w1), F(w2*w2) + (w1*shear)**2]
            for scale in [1,4,16]:
                A2 = minima[1]*scale
                r2 = A2 / 4
                exps = [ceil_log4(A2/v) for v in minima]
                moduli = (2**exps[0],)*2 + (2**exps[1],)*2
                assert exps[0] >= exps[1] >= 0
                for cx,cy in product(centres, repeat=2):
                    codes = set()
                    for c,d in points_in_disc(r2/(w2*w2),cy):
                        rest = r2 - w2*w2*((c-cy[0])**2+(d-cy[1])**2)
                        shift = (cx[0]-shear*c,cx[1]-shear*d)
                        for a,b in points_in_disc(rest/(w1*w1),shift):
                            code = tuple(x % q for x,q in zip((a,b,c,d),moduli))
                            assert code not in codes
                            codes.add(code)
                    assert len(codes) <= 4**sum(exps)
                    sets += 1
                    points += len(codes)
    return sets, points

if __name__ == '__main__':
    sets,points=run()
    print(f'Exact translated round balls: {sets}; distinct point labels checked: {points}')
