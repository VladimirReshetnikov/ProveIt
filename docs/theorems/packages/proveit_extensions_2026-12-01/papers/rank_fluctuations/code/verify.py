#!/usr/bin/env python3
"""Exact checks for the rank-fluctuation paper (standard library only).

Exhaustive Boolean quadratic sums are compared with the proposed signed
Markov chain and with independently evaluated closed counting formulas.
These finite checks support, and do not replace, the proofs in paper.tex.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]

def gf2_rank(rows):
    pivots = {}
    for row in rows:
        while row:
            p = row.bit_length()-1
            if p not in pivots:
                pivots[p] = row
                break
            row ^= pivots[p]
    return len(pivots)

def transitions(s, sign):
    p = F(1, 2**s)
    if sign:
        ans = [((s+1, sign), p/2), ((s+1, 0), p/2)]
        if s:
            ans.append(((s-1, sign), 1-p))
    else:
        assert s >= 1
        ans = [((s-1, 1), p/2), ((s-1, -1), p/2),
               ((s+1, 0), p)]
        if s >= 2:
            ans.append(((s-1, 0), 1-2*p))
    assert sum(p for _, p in ans) == 1
    return ans

def chain_laws(nmax):
    out = [{(0, 1): F(1)}]
    for n in range(nmax):
        nxt = defaultdict(F)
        for state, mass in out[-1].items():
            for child, p in transitions(*state):
                nxt[child] += mass*p
        out.append(dict(nxt))
    return out

def pprod(n):
    return prod((1-F(1, 2**j) for j in range(1, n+1)), start=F(1))

def eprod(n):
    return prod((1-F(1, 2**(2*j)) for j in range(1, n+1)), start=F(1))

def nullity_law(n):
    return {s: F(1, 2**(s*(s-1)//2))*pprod(n)/
               (pprod(s)*eprod((n-s)//2))
            for s in range(n%2, n+1, 2)}

def closed_signed_law(n):
    out = {}
    for s, p in nullity_law(n).items():
        if s:
            out[s,0] = p*(1-F(1,2**s))
        bias = F(1,2**((n-s)//2))
        for sign in (1,-1):
            mass = p*F(1,2**(s+1))*(1+sign*bias)
            if mass:
                out[s,sign] = mass
    return out

def exhaustive_quadratics(n):
    """Every polynomial with zero constant, direct sum over all 2**n inputs."""
    monomials = [(i,) for i in range(n)] + [(i,j) for i in range(n) for j in range(i+1,n)]
    truth_masks = []
    for mon in monomials:
        mask = 0
        for x in range(2**n):
            if all((x >> i)&1 for i in mon):
                mask |= 1 << x
        truth_masks.append(mask)
    counts = Counter()
    for coeff in range(2**len(monomials)):
        truth = 0
        rows = [0]*n
        for j, mon in enumerate(monomials):
            if (coeff >> j)&1:
                truth ^= truth_masks[j]
                if len(mon) == 2:
                    a,b = mon
                    rows[a] ^= 1<<b
                    rows[b] ^= 1<<a
        s = n-gf2_rank(rows)
        W = 2**n-2*truth.bit_count()
        if W:
            assert abs(W) == 2**((n+s)//2)
        counts[s, (W>0)-(W<0)] += 1
    total = 2**len(monomials)
    return {state:F(count,total) for state,count in counts.items()}, total

def gaussian_binomial(n,d):
    if d < 0 or d > n:
        return 0
    result = F(1)
    for i in range(d):
        result *= F(2**n-2**i,2**d-2**i)
    assert result.denominator == 1
    return result.numerator

def kernel_moment(n,j):
    return sum(F(gaussian_binomial(j,d)*2**(d*(d+1)//2))*
               prod((1-F(2**i,2**n) for i in range(d)),start=F(1))
               for d in range(min(n,j)+1))

def ambient_pair_law(r):
    """Exact restriction of fixed Q=sum x_2i*x_(2i+1), all ordered 2-frames."""
    def Q(x):
        return sum(((x>>(2*i))&1)*((x>>(2*i+1))&1)
                   for i in range(r//2)) % 2
    coeff_counts = Counter()
    for v in range(1,2**r):
        qv = Q(v)
        for w in range(1,2**r):
            if w == v:
                continue
            qw = Q(w)
            coeff_counts[qv, qw, Q(v^w)^qv^qw] += 1
    total = (2**r-1)*(2**r-2)
    dist = {bits:F(coeff_counts[bits],total) for bits in product((0,1),repeat=3)}
    tv = sum(abs(p-F(1,8)) for p in dist.values())/2
    bound = (2**2-1)*(F(1,2**(r//2+1))+F(1,2**r))
    assert tv <= bound
    return {"ambient_dimension":r,"subspace_dimension":2,
            "ordered_frames":total,"total_variation":str(tv),
            "proved_bound":str(bound)}

def main():
    laws = chain_laws(40)
    checks = []
    for s in range(21):
        for sign in ((1,-1) if s == 0 else (1,-1,0)):
            # Multiply E[Y_next]/2**(s/2) by sqrt(2); all terms are rational.
            scaled_mean = sum(p*child_sign*2**((child_s-s+1)//2)
                              for (child_s,child_sign),p in transitions(s,sign))
            assert scaled_mean == sign, (s,sign)
    for n in range(6):
        direct, total = exhaustive_quadratics(n)
        assert direct == laws[n] == closed_signed_law(n), n
        checks.append({"dimension":n,"quadratic_polynomials":total,
                       "state_count":len(direct),"status":"exact equality"})
    for n in range(41):
        assert laws[n] == closed_signed_law(n), n
        assert sum(nullity_law(n).values()) == 1
        for j in range(7):
            actual = sum(p*2**(j*s) for s,p in nullity_law(n).items())
            assert actual == kernel_moment(n,j), (n,j)
    constants = {}
    p = float(pprod(200)); e = float(eprod(100)); c = p/e
    delta = c*p
    constants.update(P_infinity=p,E_infinity=e,C=c,delta=delta,
                     even_zero_mass=(1-delta)/2,odd_zero_mass=(1+delta)/2,
                     limiting_total_variation=(1+delta)/2)
    moments = [{"order":2*m,"limit":prod(1+2**i for i in range(1,m)),
                "standard_gaussian":prod(range(1,2*m,2))} for m in range(1,9)]
    report={"all_checks_passed":True,"exhaustive_quadratic_checks":checks,
            "conditional_regression_states":"every valid state with nullity 0 through 20",
            "chain_closed_formula_dimensions":"0 through 40",
            "kernel_moment_orders":"0 through 6, dimensions 0 through 40",
            "fixed_ambient_restriction_checks":[ambient_pair_law(4),ambient_pair_law(6),ambient_pair_law(8)],
            "constants":constants,"limiting_even_moments":moments,
            "scope":"Finite exact checks; the infinite theorems are proved in paper.tex."}
    (ROOT/'results'/'verification.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__ == '__main__':
    main()
