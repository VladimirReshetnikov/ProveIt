"""Exact algebraic implementation of the transfer lemma (Python 3 + SymPy).

Input: a polynomial P(a,b,w) with integer coefficients and explicit variable
partition. The universal single-fold polynomial is an imported existence
result, not numerically extracted here. The code also accepts arbitrary
quadratic systems directly. Tests on small finite examples are not a proof
of single-fold representability or weak approximation.
"""
from itertools import product
from math import isqrt
import sympy as sp


def quad_system(P, parameters, natural_coordinates):
    """Quadratize P and force original coordinates to be nonnegative.

    The returned base variables are original coordinates, gate coordinates,
    and four-square coordinates. Parameters remain symbolic until specialization.
    """
    parameters = tuple(parameters)
    natural_coordinates = tuple(natural_coordinates)
    symbols = parameters + natural_coordinates
    poly = sp.Poly(P, *symbols, domain=sp.ZZ)
    base = list(natural_coordinates)
    equations = []
    terms = []
    for powers, coeff in poly.terms():
        factors = [v for v, power in zip(symbols, powers) for _ in range(power)]
        value = sp.Integer(1)
        if factors:
            value = factors[0]
            for f in factors[1:]:
                z = sp.Dummy('gate', integer=True)
                equations.append(z-value*f)
                base.append(z)
                value = z
        terms.append(coeff*value)
    equations.append(sp.Add(*terms))
    for v in natural_coordinates:
        sq = [sp.Dummy('sq', integer=True) for _ in range(4)]
        base.extend(sq)
        equations.append(v-sum(s*s for s in sq))
    return tuple(base), tuple(equations)


def build_quartic(base, Q, A=None):
    """Construct F from quadratic integer polynomials Q in base.

    Search A >= 2 by the exact critical-value test. Optional supplied A is
    also tested. All polynomial arithmetic is over QQ/ZZ, not floating point.
    """
    base = tuple(base)
    Q = tuple(sp.sympify(q) for q in Q)
    for q in Q:
        if sp.Poly(q, *base, domain=sp.ZZ).total_degree() > 2:
            raise ValueError('Q must be quadratic or lower')
    t = sp.Dummy('t', integer=True)
    u = tuple(sp.Dummy('u', integer=True) for _ in range(4))
    R = (2*t-1)*(3*t-1)
    g = t*(4*t-1)*R
    Qtilde = [q+q.subs(dict.fromkeys(base, 0))*(R-1) for q in Q]
    h = sp.expand(sum(q*q for q in Qtilde)+g)
    gradients = [sp.diff(h,v) for v in (*base,t)]

    def certificate(a):
        G = sp.groebner([*gradients, a*h-1], *base,t, domain=sp.QQ)
        return list(G) == [sp.Integer(1)]

    if A is None:
        A = 2
        while not certificate(A):
            A += 1
    elif A < 2 or not certificate(A):
        raise ValueError('A must be >=2 and pass the critical-value test')
    F = sp.expand(h+sum(A*z*z-z for z in u))
    return {'base':base, 't':t,'u':u,'A':A,'Qtilde':tuple(Qtilde),
            'h':h,'F':F,'g':g,'R':R}


def local_point(data, p):
    """Return exact rational coordinates integral at prime p, with derivative -1."""
    t = sp.Rational(1,3 if p == 2 else 2)
    return {**dict.fromkeys(data['base'], 0), data['t']:t,
            **dict.fromkeys(data['u'], 0)}


def quadratic_graph(data):
    """Quadratic complete intersection, isomorphic over Z to F=0."""
    y = tuple(sp.Dummy('y', integer=True) for _ in data['Qtilde'])
    v,w = sp.Dummy('v', integer=True),sp.Dummy('w', integer=True)
    t,A = data['t'],data['A']
    eqs = [z-q for z,q in zip(y,data['Qtilde'])]
    eqs += [v-t*(4*t-1),w-data['R']]
    eqs += [sum(z*z for z in y)+v*w+sum(A*z*z-z for z in data['u'])]
    return (y,v,w),tuple(eqs)


def r4(n):
    """Count ordered signed four-square representations by exact enumeration."""
    if n < 0:
        return 0
    b=isqrt(n)
    return sum(a*a+c*c+d*d+e*e==n
               for a,c,d,e in product(range(-b,b+1), repeat=4))


def verify():
    x=sp.Symbol('x', integer=True)
    for Q, expected in [([x*x-1], [-1,1]), ([x*x+1], []), ([x-2], [2])]:
        data=build_quartic([x],Q)
        F,t,u,A=data['F'],data['t'],data['u'],data['A']
        allvars=(*data['base'],t,*u)
        assert sp.Poly(F,*allvars).total_degree()==4
        for p in [2,3,5,7,11,13]:
            pt=local_point(data,p)
            assert F.subs(pt)==0
            assert sp.diff(F,u[0]).subs(pt)==-1
            assert all(sp.denom(z)%p for z in pt.values())
        # At integer arguments all summands are nonnegative; zero selects t=u=0.
        assert all(data['g'].subs(t,n)>=0 for n in range(-50,51))
        assert [n for n in range(-50,51) if data['g'].subs(t,n)==0]==[0]
        assert all(A*n*n-n>=0 for n in range(-50,51))
        assert [n for n in range(-50,51) if A*n*n-n==0]==[0]
        actual=[n for n in range(-4,5) if F.subs({x:n,t:0,**dict.fromkeys(u,0)})==0]
        assert actual==expected
        (ys,v,w),eqs=quadratic_graph(data)
        graph_values={**dict(zip(ys,data['Qtilde'])),v:t*(4*t-1),w:data['R']}
        assert sp.expand(eqs[-1].subs(graph_values)-F)==0
        assert all(sp.Poly(q,*allvars,*ys,v,w).total_degree()<=2 for q in eqs)
        print(f'Q={Q}; A={A}; integer base solutions={actual}; exact checks PASS')
    # Check a small polynomial compiler. No universal polynomial is instantiated.
    a,b=sp.symbols('a b', integer=True)
    base,Q=quad_system(b**3-2*a,[a],[b])
    assert all(sp.Poly(q,a,*base).total_degree()<=2 for q in Q)
    # gate variables uniquely evaluate powers; four-square counts are explicit.
    assert [r4(n) for n in range(4)]==[1,8,24,32]
    print('Quadratization degree and four-square count checks PASS')

if __name__=='__main__':
    verify()
