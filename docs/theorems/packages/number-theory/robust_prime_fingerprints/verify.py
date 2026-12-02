#!/usr/bin/env python3
"""Exact finite checks and numerical illustrations; no external packages needed.
Run in the paper directory. Not a proof checker for the asymptotic theorems.
"""
from fractions import Fraction as F
from itertools import product
from math import log, sqrt, exp, isqrt
from pathlib import Path
import csv

ROOT=Path(__file__).resolve().parent
WEIGHTS={'full':(1,6,3,8,6),'roots':(1,6,8,9)}
POLY={'full':(23887872,[270919,541838,812757,-146876,2330696,4808268,2187844,-432580,7070271,4713514,2356757]),
      'roots':(47775744,[975701,1951402,2927103,-339976,6181087,12702150,5983079,-735992,13734651,9156434,4578217])}

def mul(a,b):
    out=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): out[i+j]+=x*y
    return out

def powers(a,n):
    out=[F(1)]
    for _ in range(n): out=mul(out,a)
    return out

def check_polynomials():
    for name,weights in WEIGHTS.items():
        w=[F(x,24) for x in weights]; q=sum(x*x for x in w); h=sum(x**3 for x in w)
        a=[q,0,0,0,1-q]; b=[h,0,0,2*(q-h),0,0,1-2*q+h]
        den,c=POLY[name]
        actual=[x-y for x,y in zip(powers(a,3),powers(b,2))]
        wanted=mul([1,-2,1],[F(x,den) for x in c])
        assert actual==wanted
        assert c[2]+c[3]>0 and c[6]+c[7]>0 and all(x>0 for i,x in enumerate(c) if i not in (3,7))
        print(f'{name}: exact overlap polynomial identity and positivity certificate passed; q={q}, h={h}')

def primes(n):
    return [p for p in range(2,n+1) if all(p%d for d in range(2,isqrt(p)+1))]

def D(n):
    t=6*n
    return 16*t**4+4*t**3-128*t*t-144*t+229

def Dprime(n):
    t=6*n
    return 6*(64*t**3+12*t*t-256*t-144)

def residue_counts(p):
    """Counts I,T,D,R,Q,*, and # roots of F(n) modulo p^2."""
    out=[0]*6; rho=0
    for n in range(p):
        if D(n)%p==0:
            out[5]+=1
            if Dprime(n)%p: rho+=1
            elif D(n)%(p*p)==0: rho+=p
            continue
        # For good residues root count distinguishes all types except D/Q.
        roots=sum((x**4-6*n*x*x+x+1)%p==0 for x in range(p))
        if roots in (1,2,4):
            out[{1:3,2:1,4:0}[roots]]+=1
        elif roots==0:
            # A monic factor of degree two exists iff D, otherwise Q.
            # (x^2+a*x+b)(x^2-a*x+d): bd=1, a(d-b)=1,
            # b+d-a^2=-6n. In particular d!=b.
            split=False
            for b in range(1,p):
                d=pow(b,-1,p)
                if (d-b)%p==0: continue
                a=pow((d-b)%p,-1,p)
                if (b+d-a*a+6*n)%p==0:
                    split=True; break
            out[2 if split else 4]+=1
        else:
            raise AssertionError((p,n,roots))
    assert sum(out)==p and rho<p*p
    # Independent direct lift enumeration of the discriminant congruence.
    if p<=43:
        assert rho==sum(D(n)%(p*p)==0 for n in range(p*p))
    return out,rho

def local_probs(counts,rho,p,scheme,alphabet):
    factor=F(p,p*p-rho) if scheme=='sf' else F(1,p)
    v=[factor*x for x in counts[:5]]
    if alphabet=='roots': v=[v[0],v[1],v[3],v[2]+v[4]]
    return v+[1-sum(v)]

def disagreement(v):
    return sum(v[:-1])**2-sum(x*x for x in v[:-1])

def check_local_mgfs(v):
    # Enumerate all triples; compare the conditional formula from the paper.
    z=F(2,5); star=len(v)-1
    def dis(i,j): return int(i!=star and j!=star and i!=j)
    actual=sum(v[i]*v[j]*v[k]*z**(dis(i,j)+dis(i,k)) for i,j,k in product(range(len(v)),repeat=3))
    m=[x+v[-1] for x in v[:-1]]+[F(1)]
    assert actual==sum(x*(a+(1-a)*z)**2 for x,a in zip(v,m))
    assert sum(v[i]*v[j]*z**dis(i,j) for i,j in product(range(len(v)),repeat=2))==1-disagreement(v)*(1-z)

def tail(bs,k):
    # Exact Poisson-binomial recurrence, truncating above k.
    coeff=[F(1)]+[F(0)]*k
    for b in bs:
        coeff=[(1-b)*coeff[i]+(b*coeff[i-1] if i else 0) for i in range(k+1)]
    return sum(coeff)

def rates(weights,d):
    w=[x/24 for x in weights]; q=sum(x*x for x in w); mu=1-q
    assert 0<=d<mu
    I=(d*log(d/mu) if d else 0)+(1-d)*log((1-d)/q)
    if d==0: z=0.
    else:
        lo=0.; hi=1.
        for _ in range(80):
            z=(lo+hi)/2
            if sum(x*(1-x)*z/(x+(1-x)*z) for x in w)<d: lo=z
            else: hi=z
        z=(lo+hi)/2
    values=[log(x+(1-x)*z) for x in w]; mean=sum(x*y for x,y in zip(w,values))
    J=(d*log(z) if d else 0)-mean
    sig=sqrt(sum(x*(y-mean)**2 for x,y in zip(w,values)))
    assert J>I>0 and sig>0
    return I/2,J,sig

def main():
    check_polynomials()
    rows=[]; all_bs={(a,s):[] for a in WEIGHTS for s in ('raw','sf')}
    ps=primes(251)
    for p in ps:
        counts,rho=residue_counts(p); row=[p,*counts,rho]
        for a in WEIGHTS:
            vv={s:local_probs(counts,rho,p,s,a) for s in ('raw','sf')}
            bs={s:disagreement(v) for s,v in vv.items()}
            assert bs['sf']==bs['raw']/(1-F(rho,p*p))**2
            assert 0<=bs['raw']<=bs['sf']<1
            if p<=31:
                for v in vv.values(): check_local_mgfs(v)
            for s in ('raw','sf'):
                all_bs[a,s].append(bs[s]); row.append(str(bs[s]))
        rows.append(row)
    assert rows[0][5]==2 and rows[1][4]==3 # p=2 all Q; p=3 all R
    with (ROOT/'local_counts.csv').open('w',newline='') as f:
        wr=csv.writer(f); wr.writerow(['prime','I','T','D','R','Q','bad','rho_p2','b_full_raw','b_full_sf','b_roots_raw','b_roots_sf']); wr.writerows(rows)
    print(f'Computed exact local counts at {len(ps)} primes <= {ps[-1]}; CRT lift checks and triple-mgf enumeration passed.')
    with (ROOT/'rates.csv').open('w',newline='') as f:
        wr=csv.writer(f); wr.writerow(['alphabet','delta','all_rate','typical_rate','typical_sigma'])
        for a,weights in WEIGHTS.items():
            for d in (0,.05,.1,.2,.3,.4,.5,.6):
                vals=rates(weights,d); wr.writerow([a,d,*[f'{x:.12g}' for x in vals]])
                if d in (0,.1,.3): print(f'{a:5s} delta={d:.2f}: R_all={vals[0]:.6f}, R_typ={vals[1]:.6f}, sigma={vals[2]:.6f}')
    with (ROOT/'finite_examples.csv').open('w',newline='') as f:
        wr=csv.writer(f); wr.writerow(['alphabet','N','k','scheme','pair_tail_exact','pair_tail_decimal','r_at_mean_1_approx'])
        for a in WEIGHTS:
            for N in (10,25,len(ps)):
                for k in (0,2,int(.2*N)):
                    for s in ('raw','sf'):
                        P=tail(all_bs[a,s][:N],k)
                        assert P>0
                        # binomial(r,2)*P=1; real-valued r for illustration.
                        r=(1+sqrt(1+8/float(P)))/2
                        wr.writerow([a,N,k,s,str(P),f'{float(P):.12g}',f'{r:.12g}'])
    for a in WEIGHTS:
        for z in (F(0),F(1,4),F(1,2)):
            e=F(1)
            for bs,br in zip(all_bs[a,'sf'],all_bs[a,'raw']): e*=(1-(1-z)*bs)/(1-(1-z)*br)
            print(f'{a}: Euler-product truncation at p<={ps[-1]}, z={z}: {float(e):.9f}')
    print('All finite checks passed. Decimal examples are illustrative, not certified asymptotic error bounds.')

if __name__=='__main__': main()
