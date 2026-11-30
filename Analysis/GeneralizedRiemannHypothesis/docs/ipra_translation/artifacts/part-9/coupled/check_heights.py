"""Exact tests of subspace degree, duality, and the orbit height inequality.

All heights here are positive rational squared prices. Taking natural logs
turns their products into the additive inequalities in the report.
"""
from itertools import combinations
from math import gcd, lcm
from sympy import Matrix, Rational, diag, eye, zeros


def columns(v, vectors):
    return Matrix.hstack(*vectors) if vectors else zeros(v, 0)


def basis(a):
    return columns(a.rows, a.columnspace())


def primitive_basis(a):
    # Rational changes of basis are harmless. Clear column denominators and
    # remove their common Pluecker divisor separately in the price computation.
    b = basis(a)
    return columns(b.rows, [col * lcm(*[int(x.q) for x in col]) for col in b.columnspace()])


def minor_gcd(b):
    r = b.cols
    if r == 0:
        return 1
    g = 0
    for s in combinations(range(b.rows), r):
        g = gcd(g, abs(int(b.extract(s,range(r)).det())))
    return g


def vp(q,p):
    q = Rational(q)
    assert q
    a,b = abs(int(q.p)), int(q.q)
    z = 0
    while a%p == 0:
        a //= p
        z += 1
    while b%p == 0:
        b //= p
        z -= 1
    return z


def min_local_value(b,p):
    r = b.cols
    if not r:
        return 0
    minors = (b.extract(s,range(r)).det() for s in combinations(range(b.rows),r))
    return min(vp(x,p) for x in minors if x)


def price(w, g, charts):
    w = primitive_basis(w)
    k = minor_gcd(w)
    value = (w.T*g*w).det() / k**2
    for p, chart in charts.items():
        value *= Rational(p)**(-2*(min_local_value(chart*w,p)-vp(k,p)))
    return value


def intersections(a,b):
    ker = a.row_join(-b).nullspace()
    return basis(columns(a.rows,[a * dep[:a.cols,:] for dep in ker]))


def perp(a):
    return columns(a.rows,a.T.nullspace())


def regression():
    v = 4
    # Non-coordinate archimedean metric and two different p-adic lattices.
    a = Matrix([[1,Rational(1,2),0,0],[0,3,0,0],[0,0,2,1],[0,0,0,5]])
    g = a.T*a
    t2 = Matrix([[1,1,0,0],[0,Rational(1,2),1,0],[0,0,4,0],[0,0,0,1]])
    t3 = Matrix([[3,1,0,0],[0,1,0,0],[0,0,1,Rational(1,3)],[0,0,0,1]])
    local = {2:t2,3:t3}
    # Redundant integral rows leave these local norms unchanged.
    charts = {p:t.col_join(t.row(0)+t.row(2)) for p,t in local.items()}
    dual_charts = {p:t.inv().T for p,t in local.items()}
    e = [eye(v).col(j) for j in range(v)]
    test = [zeros(v,0), eye(v), *e]
    test.extend([
        columns(v,[e[0]+e[1],e[2]+2*e[3]]),
        columns(v,[e[0]+e[1],e[1]+e[2]]),
        columns(v,[e[0],e[2]+3*e[3]]),
        columns(v,[e[0]+Rational(2,3)*e[1],e[2]+Rational(5,2)*e[3],e[3]]),
        columns(v,[e[0]+e[1],e[1]+e[2],e[2]+e[3]]),
        columns(v,[2*e[0]+3*e[1],e[3]]),
    ])
    full = price(eye(v),g,charts)
    vals = [price(w,g,charts) for w in test]
    for w, val in zip(test,vals):
        assert val == full*price(perp(w),g.inv(),dual_charts)
        assert val == price(w*Rational(3,2),g,charts)
    strict, total = 0,0
    for i,j in combinations(range(len(test)),2):
        w,u = test[i],test[j]
        meet = price(intersections(w,u),g,charts)
        join = price(basis(w.row_join(u)),g,charts)
        assert meet*join <= vals[i]*vals[j]
        strict += bool(meet*join < vals[i]*vals[j])
        total += 1
    print(f"{total} submodular pairs ({strict} strict), {len(test)} dual-price identities; full price {full}.")

    # Diagonal signs and adjacent swaps form the signed permutation group.
    # Its invariant subspaces over every characteristic-zero extension are
    # 0 and E by the coordinate sign projectors and permutation transitivity.
    g2 = diag(1,4,16,64)
    drift, slope = 4,8
    assert g2.det() == slope**v
    gens = []
    for i in range(v):
        s = eye(v)
        s[i,i] = -1
        gens.append(s)
    for i in range(v-1):
        s = eye(v)
        s.row_swap(i,i+1)
        gens.append(s)
    for w in test:
        r = w.cols
        k = v-r
        value = price(w,g2,{})
        for s in gens:
            assert price(s*w,g2,{}) <= value * drift**r
        def loss(j):
            return j*sum(v-a for a in range(1,j+1))
        assert value*drift**loss(r) >= slope**r
        assert value*drift**loss(k) >= slope**r
    print(f"Primal and dual orbit bounds on {len(test)} subspaces in dimension 4; 84 generator comparisons.")


if __name__ == "__main__":
    regression()
