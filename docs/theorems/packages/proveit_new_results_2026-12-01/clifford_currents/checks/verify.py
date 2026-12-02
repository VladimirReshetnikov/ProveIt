#!/usr/bin/env python3
"""Finite independent checks for the Clifford-current theorems.

Exact checks use SymPy and integer lattice arithmetic. Numerical checks compare
an interval-filling implementation to scipy.optimize.linprog, then reconstruct
the full matrix constraints. These do not replace the proofs in paper.tex.
"""
from __future__ import annotations
import itertools
import json
import math
from pathlib import Path
import numpy as np
import sympy as sp
from scipy.optimize import linprog

ROOT = Path(__file__).resolve().parents[1]


def clifford(d):
    """Minimal complex Hermitian Clifford matrices for d >= 2."""
    X = sp.Matrix([[0, 1], [1, 0]])
    Y = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    Z = sp.diag(1, -1)
    I = sp.eye(2)
    q = d // 2
    out = []
    for j in range(q):
        for A in (X, Y):
            factors = [Z] * j + [A] + [I] * (q - j - 1)
            out.append(sp.kronecker_product(*factors))
    if d % 2:
        out.append(sp.kronecker_product(*([Z] * q)))
    return out[:d]


def shells(d, cutoff):
    """Full shells in the Euclidean ball of integer radius cutoff."""
    ans = {}
    for k in itertools.product(range(-cutoff, cutoff + 1), repeat=d):
        s2 = sum(t*t for t in k)
        if s2 <= cutoff*cutoff:
            ans.setdefault(s2, []).append(k)
    return dict(sorted(ans.items()))


def signed_nodes(shell):
    caps = {0.0: 1.0}
    for s2, ks in shell.items():
        if s2:
            s = math.sqrt(s2)
            caps[s] = caps[-s] = len(ks)/2
    xs = np.array(sorted(caps))
    cs = np.array([caps[x] for x in xs])
    return xs, cs


def interval_fill(xs, cs, rho, r, tol=2e-9):
    """Construct a filled interval and its global quadratic dual certificate."""
    for i, x in enumerate(xs):
        if abs(x-r) <= tol and rho <= cs[i] + tol:
            n = np.zeros(len(xs)); n[i] = rho
            return n, -x*x, 2*x
    for i in range(len(xs)):
        for j in range(i+1, len(xs)):
            L, U = xs[i], xs[j]
            M = rho - cs[i+1:j].sum()
            B = rho*r - np.dot(xs[i+1:j], cs[i+1:j])
            nl = (U*M-B)/(U-L)
            nu = (B-L*M)/(U-L)
            if -tol <= nl <= cs[i]+tol and -tol <= nu <= cs[j]+tol:
                n = np.zeros(len(xs))
                n[i+1:j] = cs[i+1:j]
                n[i], n[j] = max(0., nl), max(0., nu)
                return n, -L*U, L+U
    raise ValueError('No certified interval found in supplied node range')


def reconstruct(shell, gamma, xs, occupations):
    d, m = len(gamma), gamma[0].shape[0]
    eye = np.eye(m, dtype=complex)
    lookup = {round(float(x), 13): float(n) for x,n in zip(xs,occupations)}
    R = np.zeros((m,m), complex)
    J = [np.zeros((m,m), complex) for _ in range(d)]
    T = 0.; min_eig=1.; max_eig=0.
    for s2, ks in shell.items():
        if s2 == 0:
            M = lookup.get(0., 0.)*eye
            mats = [(ks[0], M)]
        else:
            s=math.sqrt(s2); N=len(ks)
            np_=lookup.get(round(s,13),0.)
            nm_=lookup.get(round(-s,13),0.)
            if np_ + nm_ < 1e-13:
                continue
            mats=[]
            for k in ks:
                G=sum((k[j]/s)*gamma[j] for j in range(d))
                M=((np_+nm_)*eye+(np_-nm_)*G)/N
                mats.append((k,M))
        for k,M in mats:
            R += M
            for j in range(d): J[j] += k[j]*M
            T += s2*np.trace(M).real
            vals=np.linalg.eigvalsh(M)
            min_eig=min(min_eig,float(vals.min()))
            max_eig=max(max_eig,float(vals.max()))
    return R,J,T,min_eig,max_eig


def exact_axis_state(a, rho, gamma):
    d=len(a); m=gamma[0].rows; I=sp.eye(m)
    S=sum(abs(x) for x in a)
    if S==0:
        return {(0,)*d:rho*I}, S
    K=int(sp.floor(S)); theta=S-K
    blocks={}
    for h,weight in ((K,1-theta),(K+1,theta)):
        if weight==0: continue
        if h==0:
            key=(0,)*d
            blocks[key]=blocks.get(key,sp.zeros(m))+rho*weight*I
            continue
        for i,ai in enumerate(a):
            if ai==0: continue
            q=abs(ai)/S; sign=sp.sign(ai)
            for eps in (-1,1):
                k=[0]*d; k[i]=eps*h; key=tuple(k)
                M=rho*weight*q/2*(I+eps*sign*gamma[i])
                blocks[key]=blocks.get(key,sp.zeros(m))+M
    return blocks,S


def run():
    report={"status":"PASS", "exact":{}, "floating_point":{},
            "scope":"Finite checks; not a formal verification of the analytic theorems."}
    pairs=0
    for d in range(2,8):
        gs=clifford(d); I=sp.eye(gs[0].rows)
        for i,G in enumerate(gs):
            assert G==G.H and sp.trace(G)==0
            for j,H in enumerate(gs):
                assert G*H+H*G==2*(i==j)*I
                assert sp.trace(G*H)==gs[0].rows*(i==j)
                pairs+=1
    report['exact']['Clifford_anticommutator_and_trace_pairs']=pairs

    shell_count=0; lattice_points=0
    for d,cutoff in ((2,6),(3,4),(4,3),(5,2)):
        for s2,ks in shells(d,cutoff).items():
            if not s2: continue
            N=len(ks)
            assert N>=2*d and N%2==0
            assert all(sum(k[i] for k in ks)==0 for i in range(d))
            for i in range(d):
                for j in range(d):
                    assert d*sum(k[i]*k[j] for k in ks)==(N*s2 if i==j else 0)
            shell_count+=1; lattice_points+=N
    report['exact']['full_lattice_shells']=shell_count
    report['exact']['lattice_points_in_checked_shells']=lattice_points

    axis_cases=[([sp.Rational(1,2),sp.Rational(1,2)],sp.Rational(1)),
                ([sp.Rational(1,5),-sp.Rational(2,5),sp.Rational(2,5)],sp.Rational(3,4)),
                ([sp.Rational(1,10)]*3,sp.Rational(2,3)),
                ([sp.Rational(5,4),-sp.Rational(3,2)],sp.Rational(1,2)),
                ([sp.Rational(1,7),sp.Rational(2,7),-sp.Rational(3,7),sp.Rational(2,7)],sp.Rational(4,5)),
                ([sp.Rational(0),sp.Rational(0)],sp.Rational(1))]
    for a,rho in axis_cases:
        gs=clifford(len(a)); m=gs[0].rows; I=sp.eye(m)
        blocks,S=exact_axis_state(a,rho,gs)
        R=sum(blocks.values(),sp.zeros(m))
        assert sp.simplify(R-rho*I)==sp.zeros(m)
        for i,ai in enumerate(a):
            J=sum((k[i]*M for k,M in blocks.items()),sp.zeros(m))
            assert sp.simplify(J-rho*ai*gs[i])==sp.zeros(m)
        T=sum(sum(x*x for x in k)*sp.trace(M) for k,M in blocks.items())
        theta=S-sp.floor(S)
        assert sp.simplify(T-m*rho*(S*S+theta*(1-theta)))==0
        for M in blocks.values():
            for v in M.eigenvals(): assert bool(v>=0) and bool(v<=1)
        # Exact curvature algebra, independent of the construction.
        curvature=0
        for i in range(len(a)):
            for j in range(i+1,len(a)):
                F=-sp.I*a[i]*a[j]*(gs[i]*gs[j]-gs[j]*gs[i])
                assert sp.simplify(F*F-4*a[i]**2*a[j]**2*I)==sp.zeros(m)
                curvature += 2*m*abs(a[i]*a[j])
        assert sp.simplify(rho*(m*sum(x*x for x in a)+curvature)-m*rho*S*S)==0
    report['exact']['axis_extremizer_and_curvature_cases']=len(axis_cases)

    rng=np.random.default_rng(20261201)
    max_lp_gap=max_dual_gap=max_matrix_resid=max_occ_violation=0.
    case_records=[]
    for d in (2,3,4):
        shell=shells(d,6 if d<4 else 4)
        xs,cs=signed_nodes(shell)
        gs=[np.array(G).astype(complex) for G in clifford(d)]
        m=gs[0].shape[0]
        cases=[(.25,0.),(.8,.5),(1.,math.sqrt(2)),(2.5,0.),(5.,0.),(11.,1.2)]
        cases += [(float(rng.uniform(.15,18)),float(rng.uniform(-2.5,2.5))) for _ in range(18)]
        for rho,r in cases:
            n,lam,v=interval_fill(xs,cs,rho,r)
            result=linprog(xs*xs,A_eq=np.vstack([np.ones(len(xs)),xs]),
                           b_eq=[rho,rho*r],bounds=list(zip(np.zeros(len(xs)),cs)),method='highs')
            assert result.success
            primal=float(np.dot(xs*xs,n))
            dual=float(lam*rho+v*rho*r-np.dot(cs,np.maximum(lam+v*xs-xs*xs,0)))
            lp_gap=abs(primal-result.fun); dual_gap=abs(primal-dual)
            assert lp_gap<2e-7 and dual_gap<2e-7
            max_lp_gap=max(max_lp_gap,lp_gap); max_dual_gap=max(max_dual_gap,dual_gap)
            R,J,T,lo,hi=reconstruct(shell,gs,xs,n)
            residual=max(np.max(np.abs(R-rho*np.eye(m))),abs(T-m*primal),
                         max(np.max(np.abs(J[i]-rho*(r/d)*gs[i])) for i in range(d)))
            violation=max(0.,-lo,hi-1.)
            assert residual<3e-7 and violation<3e-8
            max_matrix_resid=max(max_matrix_resid,float(residual))
            max_occ_violation=max(max_occ_violation,float(violation))
            case_records.append({'d':d,'rho':rho,'r':r,'energy_per_internal_dimension':primal,
                                 'lambda':lam,'v':v,
                                 'occupied_nodes':[[float(x),float(t)] for x,t in zip(xs,n) if t>1e-9]})
    report['floating_point'].update({
        'independent_LP_and_shell_reconstruction_cases':len(case_records),
        'max_interval_vs_scipy_LP_energy_difference':max_lp_gap,
        'max_primal_dual_difference':max_dual_gap,
        'max_full_matrix_constraint_or_energy_residual':max_matrix_resid,
        'max_occupation_bound_violation':max_occ_violation,
        'absolute_acceptance_tolerance':3e-7})
    report['interval_examples']=case_records[:6]
    out=ROOT/'checks'/'results.json'
    out.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k!='interval_examples'},indent=2))

if __name__=='__main__':
    run()
