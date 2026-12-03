#!/usr/bin/env python3
"""Exact finite checks of the compiler and representative certificates."""
import itertools
import sympy as S
from construction import compiler, projective_quadrics, lift, invert, four_squares_mod_minus_one


def at(expr, variables, values):
    return expr.subs(dict(zip(variables,values)), simultaneous=True).expand()


def main():
    T=S.symbols('T0:3')
    pos=compiler(T,[T[0]*T[2]-T[1]**2])
    neg=compiler(T,[sum(t*t for t in T)])
    high=compiler(T,[T[0]**3-T[1]**2*T[2]])
    for C in [pos,neg,high]:
        F=C['F']; v=C['v']; x=C['x']; t=S.Symbol('t')
        assert S.Poly(F,*v).total_degree()==4
        assert S.Poly(F,C['w'][0]).LC()==1
        assert S.expand(sum(z*S.diff(F,z) for z in v)-4*F)==0
        assert S.expand(F.subs({z:t*z for z in v},simultaneous=True)-t**4*F)==0
        assert S.Poly(C['octic'],x,*v).total_degree()==8
        assert S.diff(C['octic'],x).subs({x:0})==1
        assert at(F,v,[0]*len(v))==0
        # Explicit real direction (a,b)=(sqrt(2),1).
        real_dir=[0]*len(C['Z'])+[0]*5+[S.sqrt(2),1]
        assert at(F,v,real_dir)==0
        assert at(C['quartic'],(x,*v),(0,*(t*z for z in real_dir)))==0
        assert at(C['octic'],(x,*v),(0,*(t*z for z in real_dir)))==0
        print(f"homogeneity, monicity, origin and real lines: PASS (M={len(C['Z'])})")

    # Nonzero rational Veronese vectors in several charts and scalings.
    for C,points in [(pos,[(1,0,0),(1,2,4),(0,0,1),(S.Rational(1,4),S.Rational(1,2),1)]),
                     (high,[(0,0,1),(1,1,1),(8,4,32)])]:
        for p in points:
            for scalar in [S.Rational(2,3),-2]:
                zv=lift(p,C['d'],C['alphas'],scalar)
                assert all(at(q,C['Z'],zv)==0 for q in C['q'])
                pp=invert(zv,C['d'],C['alphas'])
                assert all(pp[i]*p[j]==pp[j]*p[i] for i in range(3) for j in range(3))
                vd=(*zv,0,0,0,0,0,0,0)
                assert at(C['F'],C['v'],vd)==0
    print('rational Veronese lift/inverse and line certificates: PASS')

    # Exhaustive finite field verification of projective encoding in small cases.
    # All coordinates are tested modulo 2 and 3; the normalized chart identity
    # is compared directly, not via rational division.
    T2=S.symbols('U0:2')
    for p in [2,3,5]:
        for forms in [[T2[0]**2+T2[1]**2],[T2[0]**2-T2[1]**2],[T2[0]**3-T2[1]**3]]:
            Z,q,d,alphas=projective_quadrics(T2,forms)
            funcs=[S.lambdify(Z,poly,'math') for poly in q]
            funcs0=[S.lambdify(T2,poly,'math') for poly in forms]
            actual={z for z in itertools.product(range(p),repeat=len(Z)) if any(z)
                    and all(f(*z)%p==0 for f in funcs)}
            expected=set()
            for u in itertools.product(range(p),repeat=2):
                if any(u) and all(f(*u)%p==0 for f in funcs0):
                    for c in range(1,p):
                        expected.add(tuple(int(z)%p for z in lift(u,d,alphas,c)))
            assert actual==expected,(p,forms)
    print('exhaustive projective encoding over F_2, F_3, F_5: PASS')

    # Local line directions modulo prime powers. The proof gives actual Z_p
    # directions; the finite checks merely illustrate them.
    for m in [2,4,8,16,32,64,3,9,27,81,5,25,125,7,49,11,121]:
        z=four_squares_mod_minus_one(m)
        assert (sum(a*a for a in z)+1)%m==0
        assert (sum(a*a for a in z)+1)**2%m==0
        print(f'local primitive direction mod {m:3}: {(*z,1)}')
    # For the no-case example the only rational projective point would give a
    # nonzero real solution of a sum of squares, which is impossible. Check
    # representative nonzero integer directions in the extra seven coordinates.
    for vals in itertools.product([-1,0,1],repeat=7):
        if not any(vals): continue
        w=vals[:5]; a,b=vals[5:]
        assert sum(j*j for j in w)**2+(a*a-2*b*b)**2>0
    print('extra-coordinate global anisotropy: finite smoke test PASS')
    print('All finite checks passed. They are not proofs of the general theorems.')

if __name__=='__main__': main()
