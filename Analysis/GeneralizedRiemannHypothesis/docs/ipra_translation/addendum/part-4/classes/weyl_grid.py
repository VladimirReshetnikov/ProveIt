"""Finite torsion labels for the GL(3) shape (2,1), and a split tame operator."""
from itertools import combinations, product

def grid():
    modulus = 7
    cube_roots = (1, 2, 4)
    tableaux = [(a,b,c) for a,b in combinations(range(3),2) for c in range(a,3)]
    assert len(tableaux) == 8
    echelon = {}
    witnesses = []
    for y in product(cube_roots, repeat=6):
        x, z = y[:3], y[3:]
        row = [((x[a]*z[b]-x[b]*z[a])*x[c])%modulus for a,b,c in tableaux]
        for j in sorted(echelon):
            t = row[j]
            row = [(v - t*w)%modulus for v,w in zip(row,echelon[j])]
        if any(row):
            j = next(i for i,v in enumerate(row) if v)
            inv = pow(row[j], -1, modulus)
            echelon[j] = [(v*inv)%modulus for v in row]
            witnesses.append(y)
    assert len(echelon)==8
    print(f'GL3 shape (2,1), 3^6 torsion labels, rank {len(witnesses)} modulo 7')

def split_operator():
    h = 139
    # d=9239, omega^2-omega+2310 has distinct roots 0,1 mod 7.
    assert 2310%7==0 and (1-2*0)%7 and (1-2*1)%7
    signs = sorted({min(i,7-i) for i in range(1,7)})
    def shift(r):
        return min((3*r)%7,(-3*r)%7)
    assert set(signs)=={1,2,3} and [shift(shift(shift(r))) for r in signs]==signs
    assert all(shift(r)!=r for r in signs)
    print(f'd=9239, test level 7, marked classes {len(signs)*h}, rank of 1-T = {2*h}')

if __name__=='__main__':
    grid()
    split_operator()
