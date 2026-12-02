"""Exact spherical normal form for a supplied list of rational quadratic equations.
Requires SymPy. Run `python compiler.py --demo` for two small examples.
The algorithm is a computable reduction, not a rational-solvability algorithm.
"""
from dataclasses import dataclass
from itertools import product
from math import prod
import argparse
import sympy as S

N = prod(int(p) for p in S.primerange(2, 1001) if p != 7)

@dataclass
class Output:
    variables: tuple
    P: S.Poly
    k: int
    R: int
    M: int
    critical_polynomial: S.Poly

    def factored_equation(self):
        y = self.variables[-1]
        return 7**(3*self.k)*(y*y+y) + N**3*self.P.as_expr()**3


def make_P(quadratics, xs):
    """The inputs are SymPy expressions with integer coefficients in xs."""
    xs = tuple(xs)
    assert quadratics and len(set(xs)) == len(xs)
    t, r, y = (S.Dummy(s) for s in ('t', 'r', 'y'))
    us = tuple(S.Dummy(f'u{i}') for i in range(1,5))
    ws = tuple(S.Dummy(f'w{i}') for i in range(1,5))
    z = (t, *xs, *us, r, *ws)
    Qs = []
    for q in quadratics:
        qp = S.Poly(q, *xs, domain=S.ZZ)
        if qp.total_degree() > 2:
            raise ValueError('Input must be quadratic')
        Qs.append(sum(c*t**(2-sum(e))*prod(x**a for x,a in zip(xs,e))
                      for e,c in qp.terms()))
    A = t-sum(v*v for v in (*xs,*us))
    B = t+r*r-2
    C = sum(v*v for v in z)-8
    P = S.Poly(sum(q*q for q in Qs)+A*A+B*B+C*C, *z, domain=S.ZZ)
    return z, y, P, Qs


def critical_values_polynomial(xs, t, r, Qs):
    """Compute a nonzero polynomial vanishing on every complex critical value.
    To reduce Groebner cost, use U=sum u_i^2, W=sum w_i^2, and branch on
    whether the u vector is zero or C=A, and whether w is zero or C=0.
    The same for r. Every solution in this reduced system lifts over C to
    a critical point; see README. Eliminate all coordinates except a.
    """
    U, W, a = (S.Dummy(s) for s in ('U', 'W', 'a'))
    A = t - sum(x*x for x in xs)-U
    B = t+r*r-2
    C = t*t+sum(x*x for x in xs)+U+r*r+W-8
    Q = sum(q*q for q in Qs)
    val = Q+A*A+B*B+C*C
    common = [S.diff(Q,t)+2*A+2*B+4*t*C,
              *(S.diff(Q,x)+4*x*(C-A) for x in xs), val-a]
    out = S.Poly(1,a,domain=S.QQ)
    for b1,b2,b3 in product((0,1),repeat=3):
        # First substitute explicit zeros rather than asking the basis to do it.
        sub = {}
        constraints = []
        for flag, var, expr in [(b1,U,C-A),(b2,W,C),(b3,r,B+C)]:
            if flag: constraints.append(expr)
            else: sub[var] = 0
        variables = [t,*xs,r,U,W,a]
        variables = [v for v in variables if v not in sub]
        eqs = [S.expand(f.subs(sub)) for f in common+constraints]
        g = S.groebner(eqs,*variables,order='lex',domain=S.QQ)
        univs = [S.Poly(f,a,domain=S.QQ) for f in g if f.free_symbols <= {a} and f!=0]
        if not univs:
            raise ArithmeticError('Expected a nonzero critical-value eliminant')
        out *= min(univs,key=lambda p:p.degree()).monic()
    return out.sqf_part().monic()


def compile_quadratics(quadratics, xs):
    z,y,P,Qs = make_P(quadratics,xs)
    t=z[0]; r=z[-5]
    c=[0]*5
    for e,b in P.terms(): c[sum(e)] += abs(int(b))
    R=1+3*c[3]+2*c[2]+c[1]
    M=1+4*R**4*sum(c)
    H=critical_values_polynomial(xs,t,r,Qs)
    a=H.gens[0]
    k=1
    while 7**k <= 4*N*M: k+=1
    while S.gcd(H,S.Poly(4*N**3*a**3-7**(3*k),a,domain=S.QQ)).degree()>0:
        k+=1
    return Output((*z,y),P,k,R,M,H)


def local_mod_check(p, k):
    """Return mod p witness on fixed line if p>1000; small primes use z=y=0.
    At 7 the analytic proof uses an exact 7-adic square root, not this test.
    """
    if p==7: return None
    if p<=1000: return (0,0)
    lam=(N*pow(pow(7,k,p),-1,p))%p
    for s in range(p):
        v=(4+(s*s-8)**2)%p
        D=(1-4*pow(lam*v,3,p))%p
        if D and pow(D,(p-1)//2,p)==1:
            # SymPy computes square roots exactly modulo p.
            a=int(S.sqrt_mod(D,p)); y=((a-1)*pow(2,-1,p))%p
            assert (y*y+y+pow(lam*v,3,p))%p==0
            assert (2*y+1)%p !=0
            return s,y
    raise AssertionError('The theorem guarantees a residue witness')


def demo():
    x=S.Symbol('x')
    for qs in [[x],[S.Integer(1)]]:
        out=compile_quadratics(qs,(x,))
        z=out.variables[:-1]; t=z[0]; r=z[-5]; y=out.variables[-1]
        a=out.critical_polynomial.gens[0]
        assert out.P.total_degree()==4
        assert 7**out.k>4*N*out.M
        assert S.gcd(out.critical_polynomial,S.Poly(4*N**3*a**3-7**(3*out.k),a,domain=S.QQ)).degree()==0
        print('Quadratic list:',qs,'ambient variables:',len(out.variables),
              'k:',out.k,'critical eliminant degree:',out.critical_polynomial.degree(),flush=True)
        if qs==[x]:
            # t=1,r=1,x=0,u=(1,0,0,0),w=(2,1,0,0): total norm^2=8.
            values=[1,0,1,0,0,0,1,2,1,0,0]
            assert out.P.eval(dict(zip(z,values)))==0
            print('  Explicit rational witness verified (y=0).')
        else:
            print('  No rational point by the decoding proof (1=0 impossible).')
        s=S.Symbol('s')
        subs={v:0 for v in z}; subs[z[-4]]=s
        assert S.expand(out.P.as_expr().subs(subs)-(4+(s*s-8)**2))==0
        for p in S.primerange(1001,1300):
            local_mod_check(int(p),out.k)
        print('  Verified transverse residue witnesses at all primes 1001..1299.')
        print('  Verified exact critical-value exclusion and real radial bound.')
    print('PASS: finite smoke tests; no claim of formal verification.')

if __name__=='__main__':
    ap=argparse.ArgumentParser(); ap.add_argument('--demo',action='store_true')
    args=ap.parse_args()
    if args.demo: demo()
    else: ap.print_help()
