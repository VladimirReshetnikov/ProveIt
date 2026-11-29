#!/usr/bin/env python3
"""Exact examples of the spherical cyclic-space calculation. Requires SymPy."""
import sympy as s

X = s.symbols("X")


def poly(expr):
    return s.Poly(expr, X, domain=s.QQ_I)


def models(name, roots, q=4):
    N = len(roots)
    q = s.Integer(q)
    P = poly(s.prod(X-r for r in roots))
    Q = poly(P.as_expr().subs(X,q*X) / q**N)
    # Build the unreduced forward recurrence and the spherical averages.
    # Neither a polynomial gcd nor a target dimension enters this computation.
    A0,C0 = s.zeros(N),s.zeros(N)
    coefficients = [s.S.One]
    mean0 = s.zeros(1,N)
    for i in range(N):
        t = (-1)**(i+1)*P.nth(N-1-i)/q**(i*(i+1)//2)
        coefficients.append(t)
        mean0[0,i] = coefficients[i]*(q**(N-i)-1)/(q**N-1)
        A0[0,i], C0[0,i] = q**i*t, t/q
        if i+1<N:
            A0[i+1,i] = C0[i+1,i] = -q**i
    # Work modulo the space invisible to every translate of the mean row.
    O = s.Matrix.vstack(*(mean0*A0**i for i in range(N)))
    seed = s.eye(N)[:,0]
    seen = O*seed
    for j in range(1,N+1):
        target = O*(A0**j)*seed
        extended = seen.row_join(target)
        if extended.rank() == seen.rank():
            relation, = s.linsolve((seen, -target))
            m = poly(X**j + sum(relation[i]*X**i for i in range(j)))
            break
        seen = extended
    else:
        raise AssertionError('Missing finite-dimensional Krylov relation')
    assert O.rank() == m.degree()
    G = s.gcd(P,Q).monic()
    assert m == P.exquo(G)
    dim = m.degree()
    # Physical companion on Q(i)[X]/(m); x is the class of 1.
    U = s.zeros(dim)
    for j in range(dim):
        col = poly(X**(j+1)).rem(m)
        for i in range(dim):
            U[i,j] = col.nth(i)
    x = s.eye(dim)[:,0]
    alpha, beta = q**N / q**2, q**(2*N-2)
    # Solve the rank-one Gram identity exactly in inverse Gram coordinates.
    unknowns = s.symbols('y:'+str(dim**2))
    Z = s.Matrix(dim, dim, unknowns)
    equations = list(U*Z*U.H-alpha*Z-(beta-alpha)*x*x.H)
    sol, = s.linsolve(equations, unknowns)
    H = s.Matrix(dim,dim,sol).inv()
    assert H==H.H and all(H[:i,:i].det()>0 for i in range(1,dim+1))
    assert (x.H*H*x)[0]==1
    Ustar = H.inv()*U.H*H
    C = alpha*Ustar.inv()
    assert (U*Ustar-alpha*s.eye(dim)-(beta-alpha)*x*x.H*H).applyfunc(s.cancel) == s.zeros(dim)
    assert poly(C.charpoly(X).as_expr()) == Q.exquo(G)
    mean = (x.H*H*(X*s.eye(dim)-U).inv()*x)[0]
    assert s.cancel(1+(q**N-1)*X*mean-P.as_expr().subs(X,q*X)/P.as_expr()) == 0
    # Lift both companion matrices before taking the possible dependent quotient.
    pi = s.zeros(dim,N)
    T = x
    for i in range(N):
        pi[:,i] = T
        T = coefficients[i+1]*x-U*T/q**i
    assert T.applyfunc(s.cancel) == s.zeros(dim,1)
    assert pi.rank() == dim
    assert (x.H*H*pi-mean0).applyfunc(s.cancel) == s.zeros(1,N)
    assert s.Matrix.vstack(O,pi).rank() == dim
    assert (pi*A0-U*pi).applyfunc(s.cancel) == s.zeros(dim,N)
    assert (pi*C0-C*pi).applyfunc(s.cancel) == s.zeros(dim,N)
    assert poly(A0.charpoly(X).as_expr())==P and poly(C0.charpoly(X).as_expr())==Q
    assert s.Matrix.hstack(*(U**j*x for j in range(dim))).rank()==dim
    print(name, f'N={N}, observed rank={dim}, minimal polynomial={s.factor(m.as_expr())}, gcd={s.factor(G.as_expr())}')


if __name__=='__main__':
    models('rank one', [1])
    models('single string', [1,4,16])
    models('two phases', [2,8,32,-8])
    models('overlapping strings', [2,8,8,32])
    models('repeated string', [8,32,128]*2)

    models('complex phases', [2*s.I,8*s.I,32*s.I,-8])
