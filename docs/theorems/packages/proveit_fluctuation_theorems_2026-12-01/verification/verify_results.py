#!/usr/bin/env python3
"""Exact finite checks and reproducible illustrations for the two manuscripts.

Run: python3 verify_results.py --output OUTPUT [--figures] [--figure-output DIR]
Finite checks support, but do not replace, the infinite-dimensional proofs.
Figures show exact limiting laws, not empirical verification of arithmetic inputs.
"""
from __future__ import annotations
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
import json
from math import prod, sqrt
from pathlib import Path


def gf2_rank(rows):
    basis = {}
    for x in rows:
        while x:
            p = x.bit_length() - 1
            if p in basis:
                x ^= basis[p]
            else:
                basis[p] = x
                break
    return len(basis)


def transitions(d, s):
    out = defaultdict(F)
    z = F(1, 2**d)
    if s:
        if d:
            out[d-1, s] += 1-z
        out[d+1, s] += z/2
        out[d+1, 0] += z/2
    else:
        assert d >= 1
        out[d+1, 0] += z
        if d > 1:
            out[d-1, 0] += 1-2*z
        out[d-1, 1] += z/2
        out[d-1, -1] += z/2
    assert sum(out.values()) == 1
    return dict(out)


def enumerate_quadratics(k):
    """All zero-constant quadratics, with coefficient order respecting prefixes."""
    monomials = []
    for j in range(k):
        monomials.append((j, j))
        monomials.extend((i, j) for i in range(j))
    masks = []
    for i, j in monomials:
        masks.append(sum(1 << x for x in range(2**k)
                         if (x >> i) & 1 and (x >> j) & 1))
    states = [None] * 2**len(monomials)
    rows = [0] * k
    truth = 0
    previous = 0
    for t in range(2**len(monomials)):
        coeff = t ^ (t >> 1)
        if t:
            changed = (coeff ^ previous).bit_length()-1
            truth ^= masks[changed]
            i, j = monomials[changed]
            if i != j:
                rows[i] ^= 1 << j
                rows[j] ^= 1 << i
        previous = coeff
        d = k - gf2_rank(rows)
        walsh = 2**k - 2*truth.bit_count()
        s = (walsh > 0) - (walsh < 0)
        assert walsh == 0 or walsh*walsh == 2**(k+d)
        states[coeff] = (d, s)
    return states


def finite_quadratic_checks():
    arrays = [enumerate_quadratics(k) for k in range(6)]
    law = {(0, 1): F(1)}
    checked_transitions = 0
    for k, states in enumerate(arrays):
        counts = Counter(states)
        exact = {s: F(v, len(states)) for s, v in counts.items()}
        assert exact == law, (k, exact, law)
        e2 = sum(p*s*s*2**d for (d, s), p in law.items())
        e4 = sum(p*s*s*2**(2*d) for (d, s), p in law.items())
        assert e2 == 1
        assert e4 == 3 - F(2, 2**k)
        if k < 5:
            pair_counts = Counter()
            prefix_mask = len(states)-1
            for coeff, target in enumerate(arrays[k+1]):
                pair_counts[states[coeff & prefix_mask], target] += 1
            for state, count in counts.items():
                empirical = {dest: F(n, count*2**(k+1))
                             for (src, dest), n in pair_counts.items() if src == state}
                assert empirical == transitions(*state), (k, state)
                checked_transitions += 1
            nxt = defaultdict(F)
            for state, p in law.items():
                for target, prob in transitions(*state).items():
                    nxt[target] += p*prob
            law = dict(nxt)
    for d in range(18):
        for s in (-1, 0, 1):
            if s == 0 and d == 0:
                continue
            # Exact conditional innovation variance after removing W/sqrt(2).
            e_next_square = sum(p*t*t*2**e for (e, t), p in transitions(d,s).items())
            assert e_next_square == F(s*s*2**d, 2) + F(1,2)
    return {"dimensions": list(range(6)),
            "forms_enumerated": sum(map(len, arrays)),
            "conditional_transition_rows_checked": checked_transitions,
            "all_exact_checks": "passed"}


def subspaces(r, k):
    for pivots in combinations(range(r), k):
        free = [(i,j) for i in range(k) for j in range(pivots[i]+1,r)
                if j not in pivots]
        for bits in range(2**len(free)):
            rows = [1 << j for j in pivots]
            for index,(i,j) in enumerate(free):
                if bits >> index & 1:
                    rows[i] ^= 1 << j
            yield rows


def symplectic(x,y,r):
    return sum(((x >> i)&1)*((y >> (i+1))&1)
               + ((x >> (i+1))&1)*((y >> i)&1)
               for i in range(0,r,2)) % 2


def radical_prob(r,k,d):
    if d < 0 or d > min(k,r-k) or (k-d)%2:
        return F(0)
    A = lambda n: prod((1-F(1,2**i) for i in range(1,n+1)), start=F(1))
    B = lambda n: prod((1-F(1,2**(2*i)) for i in range(1,n+1)), start=F(1))
    return (F(1,2**(d*(d-1)//2))*B(r//2)*A(k)*A(r-k)
            / (A(r)*A(d)*B((k-d)//2)*B((r-k-d)//2)))


def ambient_checks():
    count = 0
    for r in (2,4,6):
        for k in range(r+1):
            histogram = Counter()
            for rows in subspaces(r,k):
                polar = [sum(symplectic(x,y,r) << j for j,y in enumerate(rows))
                         for x in rows]
                histogram[k-gf2_rank(polar)] += 1
                count += 1
            total = sum(histogram.values())
            for d in range(k+1):
                assert F(histogram[d],total) == radical_prob(r,k,d), (r,k,d)
            mean = sum(F(n,total)*2**d for d,n in histogram.items())
            expected = 1+F((2**k-1)*(2**(r-k)-1), 2**(r-1)-1)
            assert mean == expected and mean <= 3
    return {"ambient_dimensions": [2,4,6], "subspaces_enumerated":count,
            "radical_distribution_and_second_moment": "passed"}


def convolve(left, right):
    out = defaultdict(F)
    for x,p in left.items():
        for y,q in right.items():
            out[x+y] += p*q
    return dict(out)


def collision_checks():
    weights = {0:F(1,2), 1:F(1,3), 2:F(1,6)}
    difference = defaultdict(F)
    for x,p in weights.items():
        for y,q in weights.items():
            difference[x-y] += p*q
    a = difference[0]
    residual = F(1)
    fragments = []
    for u in (F(2,3),F(3,5),F(5,7),F(7,11)):
        fragments.append(residual*(1-u))
        residual *= u
    fragments.append(residual)
    assert sum(fragments) == 1
    suffix = [{F(0): F(1)} for _ in range(len(fragments)+1)]
    for j in range(len(fragments)-1,-1,-1):
        digit = {fragments[j]*d:p for d,p in difference.items()}
        suffix[j] = convolve(digit,suffix[j+1])
    records=[]
    for radius in (F(2),F(1),F(1,2),F(1,5),F(1,11),F(1,100)):
        direct = sum(p for x,p in suffix[0].items() if abs(x)<radius)
        decomposed = a**len(fragments)
        for j,b in enumerate(fragments):
            term = sum(p*q for d,p in difference.items() if d
                       for y,q in suffix[j+1].items() if abs(b*d+y)<radius)
            decomposed += a**j*term
        assert direct == decomposed
        # Every probability measure on an interval of length L obeys this bound.
        assert direct >= radius/(2+radius)
        records.append({"radius":str(radius), "collision_probability":str(direct)})
    return {"finite_model":"5 rational fragments, three weighted digits",
            "first_difference_identity":"passed", "checks":records}


def limits_and_figures(out, figures, figure_output=None):
    import mpmath as mp
    mp.mp.dps=100
    C=mp.fprod(1-mp.mpf(2)**(-(2*j-1)) for j in range(1,220))
    A=mp.fprod(1-mp.mpf(2)**(-j) for j in range(1,440))
    laws=[]
    for parity in (0,1):
        masses=[]
        denominator=mp.mpf(1)
        for d in range(101):
            if d:
                denominator*=mp.mpf(2)**d-1
            if d%2==parity:
                masses.append((d,C/(2*denominator)))
        atom=1-2*sum(p for d,p in masses)
        target=(1+(-1 if parity==0 else 1)*A*C)/2
        assert abs(atom-target)<mp.mpf('1e-90')
        for m in range(1,13):
            moment=sum(2*p*mp.mpf(2)**(m*d) for d,p in masses)
            expected=mp.fprod(1+mp.mpf(2)**j for j in range(1,m))
            assert abs(moment/expected-1)<mp.mpf('1e-85')
        laws.append({"parity":parity,"atom_zero":str(atom),
                     "nonzero_masses":[{"d":d,"each_sign_mass":str(p)}
                                       for d,p in masses[:9]]})
    x=(1+mp.sqrt(6/mp.e-2))/3
    ws=[x,(1-x)/2,(1-x)/2]
    assert abs(sum(w*w for w in ws)-1/mp.e)<mp.mpf('1e-95')
    kappa=[]
    for eps in ('0.1','0.03','0.01','0.003','0.001'):
        e=mp.mpf(eps)
        # Root of -log(1-kappa)/kappa = 1+epsilon; avoid spurious zero.
        fn=lambda k: -mp.log1p(-k)/k-(1+e)
        lo=mp.mpf('1e-80'); hi=min(mp.mpf('.9'),4*e)
        for _ in range(360):
            mid=(lo+hi)/2
            if fn(mid)>0: hi=mid
            else: lo=mid
        kap=(lo+hi)/2
        kappa.append({"epsilon":eps,"kappa":str(kap),"kappa_over_epsilon":str(kap/e)})
    result={"C":str(C),"A":str(A),"parity_laws":laws,
            "even_moments":[int(prod(1+2**j for j in range(1,m))) for m in range(1,13)],
            "critical_digit_weights":[str(w) for w in ws],
            "heavy_traffic_roots":kappa,
            "flag_clt_variance":str(3+2*mp.sqrt(2))}
    if figures:
        out = Path(figure_output) if figure_output else out
        out.mkdir(parents=True, exist_ok=True)
        import numpy as np
        import matplotlib
        matplotlib.use('Agg')
        import matplotlib.pyplot as plt
        from scipy.special import ndtr
        plt.rcParams.update({'font.size':10,'axes.spines.top':False,
                             'axes.spines.right':False,'figure.dpi':160,
                             'savefig.bbox':'tight'})
        grid=np.linspace(0,4.5,700)
        fig,ax=plt.subplots(figsize=(6.7,4.0))
        colors=['#2b6f92','#1d4138','#b55b39']
        for theta,color in zip((-1,0,1),colors):
            G=ndtr(grid+theta)-np.exp(-2*theta*grid)*ndtr(theta-grid)
            ax.plot(grid,G,lw=2.2,color=color,label=fr'$\theta={theta}$')
        ax.set(xlabel='Scaled logarithmic collision excess',ylabel='Cumulative probability',
               title='Exact critical-window limits',ylim=(0,1.02),xlim=(0,4.5))
        ax.legend(title=r'$\sup_{0\leq s\leq1}(B(s)-\theta s)$',frameon=False)
        ax.grid(alpha=.18)
        fig.savefig(out/'critical_window.png');fig.savefig(out/'critical_window.pdf');plt.close(fig)
        fig,axes=plt.subplots(2,1,figsize=(7.0,5.7),sharex=True,sharey=True)
        for parity,ax,color in zip((0,1),axes,('#2b6f92','#b55b39')):
            vals=[0.0]; probs=[float(laws[parity]['atom_zero'])]
            for item in laws[parity]['nonzero_masses']:
                d=item['d'];v=2**(d/2)
                if v<=9:
                    vals.extend([-v,v]);probs.extend([float(item['each_sign_mass'])]*2)
            markerline,stemlines,base=ax.stem(vals,probs,basefmt=' ')
            plt.setp(markerline,color=color,markersize=5)
            plt.setp(stemlines,color=color,linewidth=2)
            ax.set(title=('Even' if parity==0 else 'Odd')+' subfield dimension',ylabel='Point mass',ylim=(0,.64))
            ax.grid(axis='y',alpha=.18)
        axes[-1].set(xlabel='Normalized rank fluctuation',xlim=(-9,9))
        fig.suptitle('Different limiting laws with identical moments',fontsize=13,y=1.01)
        fig.tight_layout();fig.savefig(out/'rank_parity_laws.png');fig.savefig(out/'rank_parity_laws.pdf');plt.close(fig)
    return result


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--output',default='results')
    parser.add_argument('--figures',action='store_true')
    parser.add_argument('--figure-output',default=None,
                        help='Figure directory; defaults to --output')
    args=parser.parse_args()
    out=Path(args.output);out.mkdir(parents=True,exist_ok=True)
    data={"scope":"Exact finite identities and limiting-formula checks; not a formal proof.",
          "quadratic_forms":finite_quadratic_checks(),
          "ambient_subspaces":ambient_checks(),
          "collision_identity":collision_checks(),
          "limiting_constants":limits_and_figures(out,args.figures,args.figure_output)}
    (out/'verification_results.json').write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps({key:value for key,value in data.items() if key!='limiting_constants'},indent=2))
    print('All checks passed; detailed results written to',out/'verification_results.json')


if __name__=='__main__':
    main()
