"""Finite exact checks of the mathematical identities; no performance claims."""
from reference import *
from itertools import combinations
from math import prod
import json
from pathlib import Path


def truth(l, a): return bool((a >> (abs(l)-1))&1)==(l>0)

def sat(cnf,a): return all(any(truth(l,a) for l in c) for c in cnf)

def components(g,a):
    selected={v for v,l in enumerate(g.lits) if truth(l,a)}
    edges={v:set() for v in selected}
    for i,j in g.edges:
        if i in selected and j in selected: edges[i].add(j);edges[j].add(i)
    c=0
    while selected:
        todo=[selected.pop()];c+=1
        while todo:
            v=todo.pop()
            for z in edges[v]&selected:
                selected.remove(z);todo.append(z)
    return c

def raw(f,p,weights,pins=(),hashes=()):
    total=expected=0
    for a in range(1<<(f.n+f.extra)):
        if not sat(f.hard,a) or not all(truth(l,a) for l in pins):continue
        if any(sum(truth(i,a) for i in row)%2!=target for row,target in hashes):continue
        cs=[components(g,a) for g in f.graphs]
        if 0 in cs:continue
        u=sum(sat(cnf,a) for cnf in f.forbidden)
        weight=prod(weights[i] if a>>i&1 else 1 for i in range(f.n))
        total+=weight*p**(u+sum(c-1 for c in cs))
        if u==0 and all(c==1 for c in cs):expected+=weight
    return total,expected%p


def compiler_checks():
    rng=random.Random(20261201);checked=0
    for n in (1,2,3):
        all_e=list(combinations(range(n),2))
        for e in range(1<<len(all_e)):
            edges=[z for i,z in enumerate(all_e) if e>>i&1]
            families=[connected_family(n,edges,domination=d,minimal=m,bipartition=b)
                      for d,m,b in [(False,False,False),(True,False,False),(True,True,False),(False,False,True)]]
            for f in families:
                for p in (2,3,5):
                    weights=[rng.randrange(p) for _ in range(n)]
                    hashes=(((1,1,n),rng.randrange(2)),) if checked%3==0 else ()
                    pins=(1,) if checked%5==0 else ()
                    actual=sum(dpll_count(N,cnf) for N,cnf in compile_family(f,p,weights,pins,hashes))
                    exp,mod=raw(f,p,weights,pins,hashes)
                    assert actual==exp,(n,edges,f,p,actual,exp)
                    assert actual%p==mod
                    checked+=1
    # true/false forbidden CNFs (including empty clauses) and zero weight.
    for forbidden in [((),),(((),),),(((1,),(-1,)),),(((1,-1),),)]:
        f=Family(1,forbidden=forbidden)
        for p in (2,3,5):
            for a in range(p):
                actual=sum(dpll_count(N,c) for N,c in compile_family(f,p,[a]))
                exp,mod=raw(f,p,[a]);assert actual==exp and actual%p==mod
                checked+=1
    return checked


def private_checks():
    checked=0
    for n in range(1,5):
        all_e=list(combinations(range(n),2))
        for emask in range(1<<len(all_e)):
            edges=tuple(e for j,e in enumerate(all_e) if emask>>j&1)
            f=connected_family(n,edges,minimal=True)
            g=f.graphs[0]
            closed=[1<<i for i in range(n)]
            for i,j in edges:closed[i]|=1<<j;closed[j]|=1<<i
            def dominates(x):return all(x&row for row in closed)
            for x in range(1<<n):
                exp=bool(dominates(x) and all(not dominates(x^(1<<i)) for i in range(n) if x>>i&1) and components(g,x)==1)
                valid=0
                for u in range(1<<n):
                    a=x+(u<<n)
                    if sat(f.hard,a) and all(not sat(c,a) for c in f.forbidden) and components(g,a)==1:valid+=1
                assert valid==int(exp),(f,x,valid,exp)
                checked+=1
    return checked


def hash_checks():
    row_checks=moment_checks=0
    for n in (2,3,4):
        for w in (1,2,3):
            dist=Counter()
            for draws in product(range(2*n),repeat=w):
                mask=0
                for a in draws:
                    if a>=n:mask^=1<<(a-n)
                dist[mask]+=1
            den=(2*n)**w
            for d in range(n+1):
                z=(1<<d)-1
                equality=Fraction(sum(c for h,c in dist.items() if (h&z).bit_count()%2==0),den)
                assert equality==(1+Fraction(n-d,n)**w)/2
                row_checks+=1
            for k in range(3):
                if k>n:continue
                for S in ([],[0],list(range(1<<n)),[1<<i for i in range(n)],[x for x in range(1<<n) if x.bit_count()%2]):
                    e1=e2=Fraction(0)
                    for rows in product(dist,repeat=k):
                        pr=Fraction(prod(dist[h] for h in rows),den**k*2**k)
                        bucket=Counter(sum(((x&h).bit_count()%2)<<j for j,h in enumerate(rows)) for x in S)
                        e1+=pr*sum(bucket.values());e2+=pr*sum(x*x for x in bucket.values())
                    mu=Fraction(len(S),2**k)
                    e2_formula=sum(Fraction(1,2**k)*((1+Fraction(n-(x^y).bit_count(),n)**w)/2)**k for x in S for y in S)
                    assert e1==mu and e2==e2_formula
                    # Actual near/far bound for every cutoff (not just theorem D).
                    for D in range(1,n+2):
                        B=sum(comb(n,i) for i in range(D))
                        G=(1+Fraction(max(0,n-D),n)**w)**k
                        assert e2<=B*mu+G*mu*mu
                    moment_checks+=1
    return row_checks,moment_checks


def fingerprint_checks():
    checked=0
    for p in (2,3,5):
        for n in (1,2,3):
            # all nonempty Boolean witness families, use all field elements
            for Sbits in range(1,1<<(1<<n)):
                S=[x for x in range(1<<n) if Sbits>>x&1]
                good=sum(sum(prod(a[i] for i in range(n) if x>>i&1) for x in S)%p!=0
                         for a in product(range(p),repeat=n))
                assert good>=(p-1)**n
                checked+=1
    return checked


def enumeration_checks():
    checked=0
    for n in range(1,4):
        for mask in range(1<<(1<<n)):
            S=[x for x in range(1<<n) if mask>>x&1]
            for cap in range(1,5):
                q0=4*(n+1)*(cap+1)
                c,calls=capped_enum(n,cap,q0,lambda pins:any(all(truth(l,x) for l in pins) for x in S))
                assert c==min(len(S),cap) and calls<=q0
                checked+=1
    return checked


def selection_checks():
    # Algebraic worst-case endpoints at the selected level. The bounds are
    # deterministic once the simultaneous concentration event holds.
    checked=0
    for n in range(1,9):
        for C in range(1,2**n+1):
            k0=(C-1).bit_length()
            for eps in (Fraction(1),Fraction(1,2),Fraction(1,100)):
                for k in range(k0,n+1):
                    mu=Fraction(C,2**k);eta=eps/64
                    lo=(1-eps/32)*mu-eta;hi=mu+eta
                    if k==k0:assert lo>Fraction(1,4)
                    if hi>=Fraction(1,4):
                        assert mu>=Fraction(15,64)
                        assert max(abs(lo-mu),abs(hi-mu))<=eps*mu
                    checked+=1
    return checked

if __name__=='__main__':
    checks={}
    checks['compiler_integer_and_modular_identities']=compiler_checks()
    checks['minimal_domination_visible_uniqueness']=private_checks()
    checks['hash_row_equalities'],checks['exact_bucket_moments']=hash_checks()
    checks['fingerprint_nonzero_families']=fingerprint_checks()
    checks['capped_enumeration']=enumeration_checks()
    checks['selection_endpoint_inequalities']=selection_checks()
    checks['total']=sum(checks.values())
    checks['status']='PASS (finite exact checks; not a proof or a fast-counter benchmark)'
    print(json.dumps(checks,indent=2))
    Path(__file__).with_name('checks.json').write_text(json.dumps(checks,indent=2)+'\n')
