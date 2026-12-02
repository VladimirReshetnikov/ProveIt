#!/usr/bin/env python3
"""Small exact checks for the research note, not a formal proof.
Requires Python 3.10+ and SymPy. No network access is needed.
"""
from itertools import product
from fractions import Fraction as F
from math import comb, factorial
import sympy as S


def ceil_log2(n: int) -> int:
    assert n >= 1
    return (n - 1).bit_length()


def parameters(N, d, s, b, H):
    D = 1 << s
    L = max(d, D)
    T = (N + 2*s*s + 2)**(s+2)
    Delta = D**s
    Q = 1 << ceil_log2(4*(s+1)*T*Delta*L)
    P = (1 << b)*Q
    A = P**L * 2**(D+L)*H
    R = (D*Delta+s+1)**s
    B = (2 + L*ceil_log2(P) + (R+1)*ceil_log2(R+1)
         + Delta*R*ceil_log2(A) + ceil_log2(Delta)
         + Delta*ceil_log2(A+1))
    return D, L, T, Delta, Q, P, A, R, B


def all_gate_lists(N, s):
    """All topologically ordered gate lists, including repeated predecessors."""
    for k in range(1, s+1):
        choices = []
        for i in range(k):
            options = [('c',)] + [('x',j) for j in range(N)]
            options += [(op,j,l) for op in ('+','*') for j in range(i) for l in range(i)]
            choices.append(options)
        for gates in product(*choices):
            for out in range(k):
                yield gates,out


def gate_polynomial(gates, out, xs):
    vals=[]
    for i,g in enumerate(gates):
        if g[0]=='c': v=S.Symbol(f'u{i}')
        elif g[0]=='x': v=xs[g[1]]
        elif g[0]=='+': v=vals[g[1]]+vals[g[2]]
        else: v=vals[g[1]]*vals[g[2]]
        vals.append(S.expand(v))
    return vals[out]


def check_small_topologies():
    x,y=S.symbols('x y')
    pts=[(S.Rational(1),S.Rational(1)),(S.Rational(1),S.Rational(3,2)),(S.Rational(3,2),S.Rational(1))]
    targets=[a+b for a,b in pts]
    count=0
    min_gap=None
    expressions=set()
    for gates,out in all_gate_lists(2,2):
        h=gate_polynomial(gates,out,(x,y))
        expressions.add(str(h))
        count+=1
        assert S.Poly(h, *sorted(h.free_symbols, key=str)).total_degree()<=4 if h.free_symbols else True
        if not ({x,y}&h.free_symbols):
            # Constant outputs, including arbitrary complex constants. The target
            # diameter gives the sharp lower bound for uniform absolute error.
            gap=(max(targets)-min(targets))/2
        else:
            assert h.free_symbols <= {x,y}
            gap=max(abs(h.subs({x:a,y:b})-v) for (a,b),v in zip(pts,targets))
        assert gap>=S.Rational(1,4)
        min_gap=gap if min_gap is None else min(min_gap,gap)
    assert min_gap==S.Rational(1,4)
    assert max(abs(S.Rational(9,4)-v) for v in targets)==min_gap
    assert count<=parameters(2,1,2,1,2)[2]
    print(f'PASS: {count} size-at-most-2 topologies (with output choices); exact gap 1/4 on 3 points for x+y.')
    print('  Polynomial forms:', ', '.join(sorted(expressions)))


def integer_separator_example():
    t,y,z=S.symbols('t y z')
    # Columns for 1,y,z,y^2,yz,z^2, after pullback via F(t)=(t,t^2).
    mons=[1,y,z,y*y,y*z,z*z]
    pull=[S.Poly(S.sympify(m).subs({y:t,z:t*t}),t) for m in mons]
    M=S.Matrix([[p.nth(i) for p in pull] for i in range(5)])
    relations=M.nullspace()
    assert relations
    hit=False
    for v in relations:
        denom=S.ilcm(*[c.q for c in v]); vv=denom*v
        J=S.expand(sum(c*m for c,m in zip(vv,mons)))
        assert J.subs({y:t,z:t*t})==0
        if J.subs({y:1,z:2})!=0:
            hit=True
            assert S.Poly(J,y,z).total_degree()<=2
            print(f'PASS: integer nullspace separator {J}; at (1,2) it is {J.subs({y:1,z:2})}.')
    assert hit


def check_nonclosed_image():
    a,b,t=S.symbols('a b t')
    image=S.Matrix([a,a*b])
    assert image.subs(a,0)[1]==0  # exact target (0,1) impossible
    assert image.subs({a:t,b:1/t})==S.Matrix([t,1])
    print('PASS: (a,ab) misses (0,1) exactly but its Laurent limit reaches it.')


def check_interpolation():
    x,y,t=S.symbols('x y t')
    pts=[(0,0),(0,1),(1,0),(1,2),(2,0)]
    values=[3,-2,7,11,0]
    l=x+3*y
    nodes=[l.subs({x:a,y:b}) for a,b in pts]
    assert len(set(nodes))==len(pts)
    p=S.interpolate(list(zip(nodes,values)),t)
    result=S.expand(p.subs(t,l))
    assert all(result.subs({x:a,y:b})==v for (a,b),v in zip(pts,values))
    N,k=2,len(pts)
    assert S.Poly(p,t).degree()<=k-1
    print(f'PASS: arbitrary 5-point labels fit by Horner interpolation with <= {4*N+3*k-3} counted gates.')


def check_bounds():
    N,d,s,b,H=2,1,1,2,2
    D,L,T,Delta,Q,P,A,R,B=parameters(N,d,s,b,H)
    assert Q>=4*(s+1)*T*Delta*L
    assert F((s+1)*T*Delta*L,Q)<=F(1,4)
    assert R>=max(comb(p+D*Delta,p) for p in range(s+1))
    # Calculate the integer denominator exactly only for a small instance.
    denom=P**L*Delta*(A+1)**Delta*factorial(R+1)*A**(Delta*R)
    assert B>=ceil_log2(denom)
    assert F(1,1<<B)<=F(1,denom)
    print(f'PASS: exact toy denominator bounds (Q={Q}, R={R}, B={B}, actual denominator bit length={denom.bit_length()}).')

if __name__=='__main__':
    check_small_topologies()
    integer_separator_example()
    check_nonclosed_image()
    check_interpolation()
    check_bounds()
    print('All exact illustrative checks passed; no asymptotic or imported theorem is machine-verified.')
