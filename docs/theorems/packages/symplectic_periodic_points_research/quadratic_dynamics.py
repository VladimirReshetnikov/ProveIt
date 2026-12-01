"""Exact quadratic graph compiler and two symplectic transfers.
Requires SymPy. This is a reduction, not a rational-point decider.
"""
from dataclasses import dataclass
from functools import reduce
import sympy as S


def _expand_vector(v):
    return S.Matrix([S.expand(i) for i in v])


def _substitute(exprs, variables, values):
    return _expand_vector(S.Matrix(exprs).subs(dict(zip(variables, values)), simultaneous=True))


@dataclass
class Graph:
    inputs: tuple
    variables: tuple
    residuals: tuple
    assignments: tuple
    original: S.Expr

    def lift(self, values):
        """Return graph coordinates, not necessarily a zero of final residual."""
        if len(values) != len(self.inputs):
            raise ValueError('wrong number of inputs')
        env = dict(zip(self.inputs, map(S.sympify, values)))
        for g, rhs in self.assignments:
            env[g] = rhs.xreplace(env)
        return tuple(env[v] for v in self.variables)


def quadratic_graph(expr, inputs):
    """Compile a factored integer polynomial without expanding high powers.
    Each gate has a unique value over any commutative ring.  Symbol names
    generated via Dummy are distinct from user symbols.
    """
    expr = S.sympify(expr)
    inputs = tuple(inputs)
    if len(set(inputs)) != len(inputs) or not all(isinstance(x, S.Symbol) for x in inputs):
        raise ValueError('inputs must be distinct symbols')
    if not expr.free_symbols <= set(inputs):
        raise ValueError('undeclared variable')
    assignments, residuals, cache = [], [], {}

    def gate(rhs):
        rhs = S.expand(rhs)
        z = S.Dummy(f'g{len(assignments)}')
        assignments.append((z, rhs))
        residuals.append(z-rhs)
        return z

    def power(a, n):
        if n == 0:
            return S.Integer(1)
        if n == 1:
            return a
        b = power(a, n//2)
        c = gate(b*b)
        return gate(c*a) if n % 2 else c

    def compile_node(e):
        if e.is_Symbol or e.is_Integer:
            return e
        if e in cache:
            return cache[e]
        if e.is_Add:
            out = reduce(lambda a,b: gate(a+b), map(compile_node,e.args))
        elif e.is_Mul:
            out = reduce(lambda a,b: gate(a*b), map(compile_node,e.args))
        elif e.is_Pow and e.exp.is_Integer and e.exp >= 0:
            out = power(compile_node(e.base), int(e.exp))
        else:
            raise ValueError(f'not an integer polynomial node: {e}')
        cache[e] = out
        return out

    residuals.append(compile_node(expr))
    variables = inputs+tuple(z for z,_ in assignments)
    return Graph(inputs, variables, tuple(residuals), tuple(assignments), expr)


def _prepare(x, q):
    x, q = tuple(x), tuple(map(S.sympify,q))
    if not x or not q or len(set(x)) != len(x):
        raise ValueError('nonempty variables and residuals required')
    if any(not f.free_symbols <= set(x) or S.Poly(f,*x,domain=S.QQ).total_degree() > 2 for f in q):
        raise ValueError('expected rational quadratic residuals')
    return x,q


@dataclass
class PolynomialMap:
    variables: tuple
    forward: S.Matrix
    inverse: S.Matrix
    reverser: S.Matrix
    n_positions: int
    witness_size: int

    def apply(self, point, inverse=False):
        return tuple(_substitute(self.inverse if inverse else self.forward,self.variables,point))

    def lift(self, x):
        if len(x) != self.witness_size:
            raise ValueError('wrong witness dimension')
        return tuple(map(S.sympify,x))+(S.Integer(0),)*(len(self.variables)-len(x))


def compact_map(x, q, h=1):
    """Theorem 3.1: kick followed by drift from a cubic potential."""
    x,q = _prepare(x,q)
    h = S.Rational(h)
    if h <= 0:
        raise ValueError('step must be positive')
    y = tuple(S.Dummy(f'y{i}') for i in range(len(q)))
    t = S.Dummy('t')
    pos = x+y+(t,)
    d = len(pos)
    mom = tuple(S.Dummy(f'p{i}') for i in range(d))
    A,P = S.Matrix(pos),S.Matrix(mom)
    V = sum(y_i*q_i for y_i,q_i in zip(y,q))+t*sum(y_i**2 for y_i in y)+t**3/3
    grad = S.Matrix([S.diff(V,w) for w in pos])
    kicked = P+h*grad
    forward = _expand_vector((A+h*kicked).col_join(kicked))
    a0 = A-h*P
    p0 = P-h*_substitute(grad,pos,a0)
    inverse = _expand_vector(a0.col_join(p0))
    reverser = _expand_vector((A-h*P).col_join(-P))
    return PolynomialMap(pos+mom,forward,inverse,reverser,d,len(x))


def hamiltonian_shear(x,q,tau=1):
    """Hamiltonian shear theorem: exact time-tau map of H=c^T q(x)."""
    x,q = _prepare(x,q)
    tau=S.Rational(tau)
    b=tuple(S.Dummy(f'b{i}') for i in range(len(q)))
    a=tuple(S.Dummy(f'a{i}') for i in range(len(x)))
    c=tuple(S.Dummy(f'c{i}') for i in range(len(q)))
    X,B,A,C=map(S.Matrix,(x,b,a,c))
    Q=S.Matrix(q)
    dq=Q.jacobian(x)
    def flow(t):
        return _expand_vector(X.col_join(B+t*Q).col_join(A-t*dq.T*C).col_join(C))
    R=X.col_join(-B).col_join(-A).col_join(C)
    return PolynomialMap(x+b+a+c,flow(tau),flow(-tau),R,len(x)+len(q),len(x))


def degree(exprs, variables):
    return max(S.Poly(f,*variables).total_degree() for f in exprs)


def check_symbolic(F):
    """Exact full polynomial identities for small examples."""
    z=S.Matrix(F.variables)
    d=F.n_positions
    zero=S.zeros(d); eye=S.eye(d)
    J=zero.row_join(eye).col_join((-eye).row_join(zero))
    jac=F.forward.jacobian(F.variables)
    assert all(S.expand(a)==0 for a in jac.T*J*jac-J)
    assert _substitute(F.forward,F.variables,F.inverse)==z
    assert _substitute(F.inverse,F.variables,F.forward)==z
    assert _substitute(F.reverser,F.variables,F.reverser)==z
    assert _substitute(F.reverser,F.variables,_substitute(F.forward,F.variables,F.reverser))==F.inverse
    jR=F.reverser.jacobian(F.variables)
    assert jR.T*J*jR==-J
    assert degree(F.forward,F.variables)<=2
    assert degree(F.inverse,F.variables)<=2


def cyclic_product(F, m):
    """Cyclic product G=C F^{×m}. The product coordinate order is by blocks."""
    if m < 2:
        raise ValueError('m must be >= 2')
    size=len(F.variables)
    blocks=[tuple(S.Dummy(f'block{i}_{j}') for j in range(size)) for i in range(m)]
    fw=[_substitute(F.forward,F.variables,blk) for blk in blocks]
    inv=[_substitute(F.inverse,F.variables,blk) for blk in blocks]
    rev=[_substitute(F.reverser,F.variables,blk) for blk in blocks]
    # G(z)_i = F(z_{i-1}); inverse G^{-1}(z)_i = F^{-1}(z_{i+1}).
    # Product symplectic form is block-diagonal in this coordinate order.
    return (tuple(v for blk in blocks for v in blk),
            S.Matrix([v for blk in fw[-1:]+fw[:-1] for v in blk]),
            S.Matrix([v for blk in inv[1:]+inv[:1] for v in blk]),
            S.Matrix([v for blk in reversed(rev) for v in blk]))
