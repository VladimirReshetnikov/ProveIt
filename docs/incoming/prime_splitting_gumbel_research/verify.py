#!/usr/bin/env python3
"""Exact finite checks for the research note. Requires SymPy (tested with 1.13+).
No external data; finite tests are not proofs of the asymptotic theorems.
"""
import csv
import itertools
import math
import warnings
from fractions import Fraction
from pathlib import Path
import sympy as sp
from sympy.utilities.exceptions import SymPyDeprecationWarning
warnings.filterwarnings('ignore', category=SymPyDeprecationWarning)

X, t = sp.symbols('X t')
D = 16*t**4+4*t**3-128*t**2-144*t+229
TYPES = [(1,1,1,1),(1,1,2),(2,2),(1,3),(4,)]
NAMES = ['I','T','D','R','Q']
OUT = Path(__file__).resolve().parent

def disc(n):
    u = 6*n
    return 16*u**4+4*u**3-128*u**2-144*u+229

def ftype(n,p):
    if disc(n)%p == 0:
        return None
    poly = sp.Poly(X**4-6*n*X**2+X+1, X, modulus=p)
    factors = poly.factor_list()[1]
    assert all(m==1 for _,m in factors)
    return tuple(sorted(g.degree() for g,m in factors))

def local(p):
    counts = dict.fromkeys(TYPES,0)
    roots=[]
    for n in range(p):
        typ=ftype(n,p)
        if typ is None: roots.append(n)
        else: counts[typ]+=1
    rho=sum(disc(n+k*p)%(p*p)==0 for n in roots for k in range(p))
    allowed=p*p-rho
    probs=[Fraction(p*counts[c],allowed) for c in TYPES]
    ram=1-sum(probs)
    assert ram==Fraction(p*len(roots)-rho,allowed)
    assert sum(counts.values())+len(roots)==p
    return rho, [counts[c] for c in TYPES], probs+[ram]

def cycle_type(perm):
    seen=set();lens=[]
    for i in range(len(perm)):
        if i in seen:continue
        j=i;size=0
        while j not in seen:
            seen.add(j);size+=1;j=perm[j]
        lens.append(size)
    return tuple(sorted(lens))

def main():
    assert sp.expand(sp.discriminant(X**4-t*X**2+X+1,X)-D)==0
    assert sp.discriminant(D,t)==-2**8*7**3*19**3*31**3
    assert sp.discriminant(2*X**4-X-2,X)==-2**2*7*19*31
    assert sp.Poly(D,t,modulus=3).is_irreducible
    assert sp.isprime(229)
    assert ftype(1,2)==(4,) and ftype(1,3)==(1,3)
    sizes=[sum(cycle_type(p)==typ for p in itertools.permutations(range(4))) for typ in TYPES]
    assert sizes==[1,6,3,8,6]
    print('Discriminant and irreducibility checks: PASS')
    print('Class sizes:',sizes)
    print('p rho_p B_I B_T B_D B_R B_Q')
    # Exact limiting CDF for r=1, using inclusion-exclusion over five types.
    subsets=list(range(1<<len(TYPES)))
    survival=[Fraction(1) for _ in subsets]
    last_cdf=Fraction(0)
    with (OUT/'local_counts.csv').open('w',newline='') as out:
        w=csv.writer(out)
        w.writerow(['prime','rho']+['B_'+n for n in NAMES]+['q_'+n for n in NAMES]+['q_ramified','completion_cdf_r1'])
        for p0 in sp.primerange(2,252):
            p=int(p0);rho,counts,probs=local(p)
            for mask in subsets:
                survival[mask]*=1-sum(probs[j] for j in range(5) if mask>>j&1)
            cdf=sum((-1)**mask.bit_count()*survival[mask] for mask in subsets)
            assert 0<=last_cdf<=cdf<=1
            last_cdf=cdf
            w.writerow([p,rho,*counts,*map(str,probs),str(cdf)])
            if p<=31 or p in (101,251): print(p,rho,*counts,'  CDF=%.8f'%float(cdf))
    print('Wrote local_counts.csv; exact CDF fractions, not floating-point arithmetic.')
    # Illustrative finite family samples; all arithmetic is exact.
    print('First ten positive squarefree-discriminant parameters:')
    valid=[]
    for n in range(1,100):
        d=disc(n)
        if all(e==1 for e in sp.factorint(d).values()):
            valid.append((n,d))
            if len(valid)==10: break
    print(valid)
    assert len(valid)==10
    print('All finite checks PASS. The asymptotic arguments are in the note.')
if __name__=='__main__': main()
