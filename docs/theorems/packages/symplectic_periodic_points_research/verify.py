"""Finite exact regression tests. No decision procedure or formal proof."""
import sympy as S
import json
from pathlib import Path
from quadratic_dynamics import quadratic_graph, compact_map, hamiltonian_shear, check_symbolic, degree, _substitute, cyclic_product

x,z=S.symbols('x z')
F=compact_map((x,z),(x*x+z*z-1,),S.Rational(2,3))
check_symbolic(F)
assert degree(F.forward,F.variables)==degree(F.inverse,F.variables)==2
for a,b in [(1,0),(0,-1),(S.Rational(3,5),S.Rational(4,5))]:
    p=F.lift((a,b))
    assert F.apply(p)==p==F.apply(p,True)
print('PASS compact circle: exact inverse, symplectic Jacobian, reverser, degree, rational witnesses')

# With h=1 and a fixed original position, t=2 and r=1 give monotone escape.
G=compact_map((x,z),(x*x+z*z-1,))
p=list(G.lift((1,0))); d=G.n_positions; p[d-1]=2; p[-1]=1
for k in range(6):
    assert p[d-1]>=2**(2**k)
    prev=p[-1]; p=G.apply(p); assert p[-1]>=prev
print('PASS finite forward double-exponential lower bounds, 6 exact iterates')
p=list(G.lift((1,0))); p[d-1]=2; p[-1]=-5
for k in range(6):
    assert p[d-1]>=2**(2**k)
    prev=p[-1]; p=G.apply(p,True); assert p[-1]<=prev
print('PASS finite backward double-exponential lower bounds, 6 exact iterates')

# Quadratic graph lift for nonquadratic input, with a rational zero.
expr=(x*x+z*z-1)**3
Q=quadratic_graph(expr,(x,z))
assert all(S.Poly(q,*Q.variables).total_degree()<=2 for q in Q.residuals)
for vals in [(1,0),(2,3),(S.Rational(3,5),S.Rational(4,5))]:
    lift=Q.lift(vals)
    subst=dict(zip(Q.variables,lift))
    res=tuple(q.xreplace(subst) for q in Q.residuals)
    assert res[:-1]==(0,)*(len(res)-1)
    assert res[-1]==expr.subs(dict(zip((x,z),vals)))
    if not res[-1]:
        C=compact_map(Q.variables,Q.residuals)
        assert C.apply(C.lift(lift))==C.lift(lift)
print('PASS nonquadratic graph compilation, graph evaluation and fixed-point lifts')

# Near-round octic examples from the source formula.  M=10^6 is sufficient
# for the coefficient-bound choice in the source at epsilon=1/2, dimension 3.
Y,W,Z=S.symbols('Y W Z'); R=Y**2+W**2+Z**2; M=10**6
results=[]
for label,P,known in [('input f=1',(1-Z)**4,[(0,0,1)]),('input f=x',Y**2*(1-Z)**2,[(0,0,1),(0,0,-1)])]:
    H=2*M*M*(R**4-1)-P**2
    graph=quadratic_graph(H,(Y,W,Z))
    C=compact_map(graph.variables,graph.residuals)
    assert degree(C.forward,C.variables)==2
    for vals in known:
        lift=graph.lift(vals)
        assert all(q.xreplace(dict(zip(graph.variables,lift)))==0 for q in graph.residuals)
        assert C.apply(C.lift(lift))==C.lift(lift)
    results.append({'source':label,'phase_dimension':len(C.variables),'original_points_tested':known,'degree':2})
print('PASS source octic near-round formula, known-point examples; uniqueness is by source theorem, not enumeration')

# Shear: full symbolic identities, explicit powers and smooth circle witness.
T=hamiltonian_shear((x,z),(x*x+z*z-1,))
check_symbolic(T)
Zvec=S.Matrix(T.variables)
for j in (-13,-1,0,1,7,19):
    it=Zvec+j*(T.forward-Zvec)
    assert degree(it,T.variables)<=2
    assert _substitute(T.forward,T.variables,it)==Zvec+(j+1)*(T.forward-Zvec)
assert T.apply(T.lift((1,0)))==T.lift((1,0))
print('PASS Hamiltonian shear: symbolic symplecticity, inverse, reverser and six iterate identities')
Path('examples.json').write_text(json.dumps(results,indent=2)+'\n')
# A cyclic product of three circle maps. Exact rational period 3.
vs,fw,inv,rev=cyclic_product(G,3)
a,b=G.lift((1,0)),G.lift((0,1))
p=a+a+b
v=p
for j in range(1,4):
    v=tuple(_substitute(fw,vs,v))
    assert (v==p)==(j==3)
assert tuple(_substitute(inv,vs,_substitute(fw,vs,p)))==p
assert degree(fw,vs)==degree(inv,vs)==2
J0=S.zeros(G.n_positions).row_join(S.eye(G.n_positions)).col_join((-S.eye(G.n_positions)).row_join(S.zeros(G.n_positions)))
J=S.diag(J0,J0,J0)
Df=fw.jacobian(vs)
assert all(S.expand(a)==0 for a in Df.T*J*Df-J)
R=rev.jacobian(vs)
assert R.T*J*R==-J
print('PASS cyclic product: exact period 3, quadratic degree, product symplecticity, anti-symplectic reverser')
print('All finite checks passed. No Lean kernel verification claimed.')
