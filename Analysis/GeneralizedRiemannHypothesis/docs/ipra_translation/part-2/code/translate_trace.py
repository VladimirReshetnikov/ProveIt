"""Exact operator-commutant and rank checks for the translate-budget lemma."""
from fractions import Fraction as F
from itertools import product
from collections import deque


def tr(a):
    return tuple(zip(*a))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def mul(a, b):
    bt = tr(b)
    return tuple(tuple(dot(row, col) for col in bt) for row in a)


def eye(n):
    return tuple(tuple(F(i == j) for j in range(n)) for i in range(n))


def flatten(a):
    return tuple(x for row in a for x in row)


def rref(rows):
    a = [list(map(F, row)) for row in rows]
    pivots = []
    for j in range(len(a[0])):
        i = len(pivots)
        k = next((k for k in range(i, len(a)) if a[k][j]), None)
        if k is None:
            continue
        a[i], a[k] = a[k], a[i]
        pivot = a[i][j]
        a[i] = [x / pivot for x in a[i]]
        for k in range(len(a)):
            if k != i and a[k][j]:
                coeff = a[k][j]
                a[k] = [x - coeff * y for x, y in zip(a[k], a[i])]
        pivots.append(j)
    return a, pivots


def null_basis(rows, n):
    a, pivots = rref(rows)
    basis = []
    for k in range(n):
        if k not in pivots:
            x = [F(i == k) for i in range(n)]
            for i, j in enumerate(pivots):
                x[j] = -a[i][k]
            basis.append(x)
    return basis


def inverse(a):
    n = len(a)
    reduced, pivots = rref([list(row) + list(unit) for row, unit in zip(a, eye(n))])
    assert pivots == list(range(n))
    return tuple(tuple(row[n:]) for row in reduced)


def range_projector(columns):
    mat = tr(columns)
    return mul(mul(mat, inverse(mul(columns, mat))), columns)


def commutant_average(gens, projector):
    n = len(projector)
    units = eye(n*n)
    constraints = []
    for g in gens:
        cols = []
        for u in units:
            x = tuple(u[i*n:(i+1)*n] for i in range(n))
            a, b = flatten(mul(x,g)), flatten(mul(g,x))
            cols.append(tuple(v-w for v,w in zip(a,b)))
        constraints.extend(tr(cols))
    basis = null_basis(constraints, n*n)
    proj_vec = mul(range_projector(basis), tr([flatten(projector)]))
    xs = tuple(row[0] for row in proj_vec)
    return tuple(xs[i*n:(i+1)*n] for i in range(n))


def group(gens):
    out = {eye(len(gens[0]))}
    queue = deque(out)
    while queue:
        x = queue.popleft()
        for g in gens:
            y = mul(g,x)
            if y not in out:
                out.add(y)
                queue.append(y)
    return out


def run():
    n, s, U = 4, 2, 4
    shift = tuple(tuple(F(i == (j+1)%n) for j in range(n)) for i in range(n))
    sign = tuple(tuple(F(i == j)*(-1 if j==0 else 1) for j in range(n)) for i in range(n))
    columns = [(1,0,1,0), (1,1,0,0)]
    projector = range_projector(columns)
    for gens, expected in [([shift,sign], True), ([eye(n)], False)]:
        avg = commutant_average(gens, projector)
        gs = group(gens)
        orbit = [flatten(mul(mul(g,projector),tr(g))) for g in gs]
        explicit = [sum(x)/len(gs) for x in zip(*orbit)]
        assert tuple(explicit)==flatten(avg)
        variance = sum((F(n,s)*avg[i][j] - (i==j))**2
                       for i,j in product(range(n),repeat=2))
        accepted = variance <= F(9*n,25*U)
        assert accepted == expected
        print("group order", len(gs), "variance", variance,
              "threshold", F(9*n,25*U), "accepted", accepted)
        if accepted:
            # Greedy rank of the original columns, never of their average.
            span = []
            selected = 0
            while len(span) < n*(1-F(1,U)):
                candidates = []
                for g in gs:
                    rows, piv = rref(span + list(tr(mul(g,tr(columns)))))
                    candidates.append(rows[:len(piv)])
                best = max(candidates,key=len)
                assert len(best)>len(span)
                span = best
                selected += 1
            assert len(span)>=3
            print("greedy translates:", selected, "resulting rank:",len(span))


if __name__=="__main__":
    run()
