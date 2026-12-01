"""Seeded independent brute-force tests for the reduction, not the fast MM theorem."""
import random
from reference import RangeIntersectionIndex, SharedThresholdIndex, brute

rng = random.Random(20261201)
checks = 0
for n in range(1, 8):
    for s in range(1,n+1):
        for da, db in [(1,1),(1,2),(2,2),(3,2)]:
            A = [[tuple(rng.randrange(-3,4) for _ in range(da)) for k in range(n)] for i in range(n)]
            B = [[tuple(rng.randrange(-3,4) for _ in range(db)) for j in range(n)] for k in range(n)]
            U = [[rng.randrange(-3,4) for k in range(n)] for i in range(n)]
            V = [[rng.randrange(-3,4) for j in range(n)] for k in range(n)]
            idx = RangeIntersectionIndex(A,B,U,V,s)
            for q in range(25):
                i,j = rng.randrange(n),rng.randrange(n)
                ra = tuple((rng.randrange(-5,5),rng.randrange(-4,6)) for _ in range(da))
                rb = tuple((rng.randrange(-5,5),rng.randrange(-4,6)) for _ in range(db))
                assert idx.query(i,j,ra,rb) == brute(A,B,U,V,i,j,ra,rb)
                checks += 1
        A = [[rng.randrange(-3,4) for _ in range(n)] for _ in range(n)]
        B = [[rng.randrange(-3,4) for _ in range(n)] for _ in range(n)]
        for sign in (False,True):
            U = [[rng.randrange(-3 if sign else 0,4) for _ in range(n)] for _ in range(n)]
            V = [[rng.randrange(-3 if sign else 0,4) for _ in range(n)] for _ in range(n)]
            for rev in (False,True):
                idx = SharedThresholdIndex(A,B,U,V,s,reverse=rev)
                for i in range(n):
                    for j in range(n):
                        for t in range(-5,6):
                            expected = sum(U[i][k]*V[k][j] for k in range(n)
                               if (min(A[i][k],B[k][j]) >= t if rev else max(A[i][k],B[k][j]) <= t))
                            assert idx.query(i,j,t) == expected
                            checks += 1
                        if not sign:
                            values = []
                            for k in range(n):
                                values += [min(A[i][k],B[k][j]) if rev else max(A[i][k],B[k][j])] * (U[i][k]*V[k][j])
                            values.sort(reverse=rev)
                            for rank,value in enumerate(values,1):
                                assert idx.select(i,j,rank) == value
                                checks += 1
                            for rank in (0,len(values)+1):
                                try:
                                    idx.select(i,j,rank)
                                except ValueError:
                                    pass
                                else:
                                    raise AssertionError('invalid rank accepted')
                                checks += 1
print(f'PASS: {checks} independent equality / invalid-rank checks (seed 20261201).')
