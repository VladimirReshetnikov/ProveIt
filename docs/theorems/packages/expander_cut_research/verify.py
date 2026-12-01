#!/usr/bin/env python3
"""Exact finite checks of the new transfer. Python stdlib only.
No test purports to verify the imported asymptotic lower bounds.
"""
from collections import Counter
from itertools import combinations, permutations, product
import argparse, json, random
from math import prod
from pathlib import Path


def encoding(m):
    names = [('a', t, i) for t in range(1,m) for i in range(1,m)]
    names += [('z',t,i,j) for t in range(1,m-1) for i in range(1,m) for j in range(1,m) if i!=j]
    idx={v:i for i,v in enumerate(names)}; n=len(names)
    lin=[0]*n; quad=Counter(); c=0; labels=[[] for _ in names]
    def pair(i,j,w):
        if i==j: lin[i]+=w
        else: quad[tuple(sorted((i,j)))]+=w
    def square(ids):
        nonlocal c
        c+=1
        for i in ids: lin[i]-=1
        for i,j in combinations(ids,2): pair(i,j,2)
    for t in range(1,m): square([idx['a',t,i] for i in range(1,m)])
    for i in range(1,m): square([idx['a',t,i] for t in range(1,m)])
    gates=[]
    for t in range(1,m-1):
        for i in range(1,m):
            for j in range(1,m):
                if i==j: continue
                a,b,z=idx['a',t,i],idx['a',t+1,j],idx['z',t,i,j]
                gates.append((a,b,z)); pair(a,b,1); pair(a,z,-2); pair(b,z,-2); lin[z]+=3
                labels[z].append((i,j))
    for i in range(1,m):
        labels[idx['a',1,i]].append((0,i)); labels[idx['a',m-1,i]].append((i,0))
    # anchor is -1
    k=Counter({(-1,i):2*w for i,w in enumerate(lin)})
    for (i,j),w in quad.items():
        k[-1,i]+=w; k[-1,j]+=w; k[i,j]-=w
    k={e:w for e,w in k.items() if w}
    return dict(m=m,names=names,idx=idx,c=c,lin=lin,quad=quad,k=k,labels=labels,gates=gates,B=sum(map(abs,k.values())))


def actual_energy(E,s):
    m=E['m']; ix=E['idx']
    return (sum((sum(s[ix['a',t,i]] for i in range(1,m))-1)**2 for t in range(1,m))
        +sum((sum(s[ix['a',t,i]] for t in range(1,m))-1)**2 for i in range(1,m))
        +sum(s[a]*s[b]-2*s[a]*s[z]-2*s[b]*s[z]+3*s[z] for a,b,z in E['gates']))


def cut_sums(E,s):
    def bit(i): return 0 if i==-1 else s[i]
    plus=minus=0
    for (i,j),k in E['k'].items():
        if bit(i)!=bit(j):
            plus+=max(k,0); minus+=max(-k,0)
    return plus,minus


def check_energy(E,s):
    Q=actual_energy(E,s)
    Q2=E['c']+sum(w*b for w,b in zip(E['lin'],s))+sum(w*s[i]*s[j] for (i,j),w in E['quad'].items())
    A,C=cut_sums(E,s)
    assert Q>=0 and Q==Q2 and 2*Q==2*E['c']+A-C and max(A,C)<=E['B']
    return Q


def monomial(E,s): return tuple(sorted(x for b,L in zip(s,E['labels']) if b for x in L))


def tours(m):
    for order in permutations(range(1,m)):
        seq=(0,)+order+(0,)
        yield order,tuple(sorted(zip(seq,seq[1:])))


def canonical(E,order):
    s=[0]*len(E['names']); ix=E['idx']
    for t,i in enumerate(order,1): s[ix['a',t,i]]=1
    for a,b,z in E['gates']: s[z]=s[a]*s[b]
    return s


def mul(a,b,p,m):
    out=[0]*(m+1)
    for i,x in enumerate(a[:m+1]):
        for j,y in enumerate(b[:m+1-i]): out[i+j]=(out[i+j]+x*y)%p
    return out


def power(a,D,p,m):
    out=[1]+[0]*m
    while D:
        if D&1: out=mul(out,a,p,m)
        a=mul(a,a,p,m); D//=2
    return out


def root(D,p,m):
    assert D%p
    a=[1]+[0]*m
    for j in range(1,m+1):
        old=power(a,D,p,m)[j]
        a[j]=((int(j==1)-old)*pow(D,-1,p))%p
    assert power(a,D,p,m)==[1,1]+[0]*(m-1)
    return a


def extract_check(E,D,p,x):
    # Directly enumerate the cut monomials after specialization. The
    # coefficient counters are integer exponents, not residues.
    m=E['m']; R=root(D,p,m); total=0; selected=0
    for s in product((0,1),repeat=len(E['names'])):
        A,C=cut_sums(E,s)
        if D*(A-C)!=-2*D*E['c']: continue
        selected+=1; f=[1]+[0]*m
        for label in monomial(E,s):
            R_x=[r*pow(x[label],i,p)%p for i,r in enumerate(R)]
            f=mul(f,power(R_x,D,p,m),p,m)
        total=(total+f[m])%p
    expected=sum(prod(x[e] for e in edges) for _,edges in tours(m))%p
    assert total==expected
    return selected,total


def cut_polynomial(vertices,edges,D,weights,p,root=0):
    rest=[i for i in vertices if i!=root]; ans=0
    for bits in product((0,1),repeat=len(rest)):
        s=dict(zip(rest,bits)); s[root]=0
        term=1
        for e,w in zip(edges,weights):
            if s[e[0]]!=s[e[1]]: term=term*pow(w,D,p)%p
        ans=(ans+term)%p
    return ans


def components(n,edges):
    parent=list(range(n))
    def find(x):
        while parent[x]!=x: x=parent[x]
        return x
    for a,b in edges: parent[find(a)]=find(b)
    return len({find(x) for x in range(n)})


def extension_degree(q,n):
    l=0
    while q**((l+1)**2)<=n:l+=1
    return l,prod(q**j-1 for j in range(1,l+1))


def run():
    rng=random.Random(20261201); report={}; counts={}
    for m in (2,3):
        E=encoding(m); zero=Counter(); number=0
        assert len(E['names'])+1==1+(m-1)**2+(m-2)**2*(m-1)
        for s in product((0,1),repeat=len(E['names'])):
            number+=1
            if check_energy(E,s)==0: zero[monomial(E,s)]+=1
        assert zero==Counter(edges for _,edges in tours(m))
        counts[str(m)]={'assignments':number,'valid':sum(zero.values()),'B':E['B']}
    report['exhaustive_energy_and_monomials']=counts
    large={}
    for m in (4,5,6,7):
        E=encoding(m); valid=0; sampled=0
        for order,edges in tours(m):
            s=canonical(E,order);assert check_energy(E,s)==0 and monomial(E,s)==edges;valid+=1
        for _ in range(1000):
            s=[rng.randrange(2) for _ in E['names']]; Q=check_energy(E,s)
            if Q==0: assert len(monomial(E,s))==m
            sampled+=1
        large[str(m)]={'canonical_tours':valid,'random_bit_vectors':sampled,'B':E['B'],'bits':len(E['names'])}
    report['larger_energy_checks']=large
    roots=0
    for p in (2,3,5,7,11):
        for D in (1,2,3,4,6,7,9,15,21,35,105,4095):
            if D%p:
                for m in (2,3,5,10): root(D,p,m);roots+=1
    report['truncated_roots']=roots
    ext=[]
    for m in (2,3):
        E=encoding(m)
        for p,D in ((2,1),(2,3),(2,21),(3,2),(3,16),(5,4),(5,96),(7,6)):
            for _ in range(4):
                x={(i,j):rng.randrange(p) for i in range(m) for j in range(m) if i!=j}
                count,value=extract_check(E,D,p,x)
                ext.append({'m':m,'p':p,'D':D,'selected_tours':count,'value':value})
    report['coefficient_extraction_checks']=len(ext)
    # Three branch sets, each containing two vertices, connected by tree edges.
    # Additional edges between branch pairs deliberately have weight 1.
    edges=[(0,1),(2,3),(4,5),(1,2),(3,4),(0,5),(0,3),(1,4),(2,5)]
    triangle=[(0,1),(1,2),(0,2)]
    tests=0
    for p,D in ((2,1),(3,2),(5,4),(7,5),(2,21)):
        for x in product(range(p),repeat=3):
            w=[0,0,0,*x,1,1,1]
            assert cut_polynomial(range(6),edges,D,w,p)==cut_polynomial(range(3),triangle,D,x,p)
            tests+=1
    report['minor_projection_evaluations']=tests
    tests=0
    # Direct point evaluations of the univariate power on prime fields.
    for p in (2,3,5,7):
        for _ in range(100):
            w=[rng.randrange(p) for _ in edges]
            c=components(6,[e for e,x in zip(edges,w) if x==0])
            assert cut_polynomial(range(6),edges,p-1,w,p)==pow(2,c-1,p);tests+=1
    report['prime_field_point_evaluations']=tests
    # Verify the same exponent in GF(2^j), j=1,2,3,4 (irreducible binary polynomials).
    def gf_mul(a,b,mod,j):
        ans=0
        while b:
            if b&1: ans^=a
            b>>=1;a<<=1
            if a&(1<<j):a^=mod
        return ans
    def gf_pow(a,k,mod,j):
        ans=1
        while k:
            if k&1:ans=gf_mul(ans,a,mod,j)
            a=gf_mul(a,a,mod,j);k>>=1
        return ans
    D=prod(2**j-1 for j in range(1,5)); tests=0
    for j,mod in ((1,0b11),(2,0b111),(3,0b1011),(4,0b10011)):
        assert (2**j-1)>0 and D%(2**j-1)==0
        for x in range(2**j): assert gf_pow(x,D,mod,j)==int(x!=0);tests+=1
        for _ in range(30):
            w=[rng.randrange(2**j) for _ in edges]
            c=components(6,[e for e,x in zip(edges,w) if x==0]); result=0
            for s in product((0,1),repeat=5):
                bits=(0,)+s; val=1
                for e,x in zip(edges,w):
                    if bits[e[0]]!=bits[e[1]]:val=gf_mul(val,gf_pow(x,D,mod,j),mod,j)
                result^=val
            assert result==int(c==1);tests+=1
    report['extension_field_checks']=tests
    tests=0
    for q in (2,3,4,5,7,9,16,25,101):
        for n in (q,q**4,q**9,q**16,q**25+1,10**30):
            l,D=extension_degree(q,n)
            assert 1<=D<=n and all(D%(q**j-1)==0 for j in range(1,l+1))
            assert all(D%p for p in (2,3,5,7,101) if q%p==0)
            tests+=1
    report['exponent_budget_checks']=tests
    report['status']='All exact finite checks passed; imported lower bounds not verified.'
    return report


def export(m,path):
    E=encoding(m)
    obj={'m':m,'anchor':-1,'bit_labels':[list(n) for n in E['names']],
        'constant_energy':E['c'],'B':E['B'],'signed_edge_exponents':[[i,j,k] for (i,j),k in sorted(E['k'].items())],
        'variable_labels':[[list(x) for x in L] for L in E['labels']],
        'note':'Missing edge exponent is zero. This is the complete-graph energy certificate before minor projection.'}
    Path(path).write_text(json.dumps(obj,indent=2)+'\n')

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--report',default='verification.json');ap.add_argument('--example',default='example_m3.json');ap.add_argument('--order',type=int,default=3);a=ap.parse_args()
    report=run();Path(a.report).write_text(json.dumps(report,indent=2)+'\n');export(a.order,a.example);print(json.dumps(report,indent=2))
