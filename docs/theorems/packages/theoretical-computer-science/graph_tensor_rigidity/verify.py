#!/usr/bin/env python3
"""Finite exact checks for the research note; not a spectrum or rank solver."""
from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter
import json, random
from pathlib import Path

HERE = Path(__file__).resolve().parent
counts = Counter()

def check(condition, name):
    if not condition:
        raise AssertionError(name)
    counts[name] += 1

def omega(x, y, z):
    x,y,z = sorted(map(F,(x,y,z)), reverse=True)
    return x+y+(max(F(0),(x+y)*z-x*y)**2/(4*x*y*z) if z else 0)

def pq(u):
    u=F(u)
    return 1-1/(4*u*u), F(1,2)+1/(4*u)

def metric(a,b,u):
    if a==b: return F(0)
    p,q=pq(u)
    return p if {a,b}=={0,1} else q

def mass_slack(a,d):
    return sum(a)**2/4-sum(a[i]*a[j]*d[i][j] for i,j in combinations(range(len(a)),2))

def verify_mass():
    rng=random.Random(379)
    for u in [F(1001,1000),F(3,2),F(2),F(7,2),F(100),F(1000000)]:
        p,q=pq(u); d=[[metric(i,j,u) for j in range(3)] for i in range(3)]
        check(0<q<p<1 and p<2*q,'profile distances')
        for i,j,k,l in product(range(3),repeat=4):
            check(d[i][j]*d[k][l]<=d[i][k]*d[j][l]+d[i][l]*d[j][k],'Ptolemy on profile')
        for _ in range(150):
            a=[F(rng.randrange(100),rng.randrange(1,20)) for _ in range(3)]
            x,y,z=a
            rhs=p*(x-y)**2/4+(z-(x+y)/(2*u))**2/4
            check(mass_slack(a,d)==rhs>=0,'exact mass square factorization')
            for i in range(3):
                s=F(rng.randrange(20),7); pert=a.copy();pert[i]+=s
                row=sum(a[j]*d[i][j] for j in range(3))
                check(mass_slack(pert,d)==rhs+s*(sum(a)/2-row)+s*s/4,'mass perturbation identity')
        check(mass_slack([u,u,F(1)],d)==0,'mass equality')
        for i in range(3):
            check(sum(a*d[i][j] for j,a in enumerate([u,u,F(1)]))==u+F(1,2),'stationary mass rows')
        for k in range(1,15):
            if k>=u: continue
            labels=[j%2 for j in range(2*k)]+[2]
            m=len(labels); H=u+2; t=u-k
            Y=sum(metric(labels[i],labels[(i+1)%m],u) for i in range(m))
            S=sum(metric(labels[i],labels[j],u) for i,j in combinations(range(m),2))
            r=sum(metric(0,c,u)+metric(1,c,u) for c in labels)
            E=S+t*r+t*t*p
            xi=S-k*Y+k*(k-1)*p; eta=r-Y-p; s=(2*u+1)**2/4-E
            delta=H-1+1/(4*u)-Y-(H-m)*p
            check(xi==eta==s==delta==0,'cycle equality slacks')
            check(u*delta==s+xi+t*eta,'cycle slack decomposition at equality')
            # All three-point labelings for triangles and a sample of long ones.
            for trial in range(30):
                c=[rng.randrange(3) for _ in range(m)]
                Y=sum(metric(c[i],c[(i+1)%m],u) for i in range(m))
                S=sum(metric(c[i],c[j],u) for i,j in combinations(range(m),2))
                r=sum(metric(0,x,u)+metric(1,x,u) for x in c)
                E=S+t*r+t*t*p
                xi=S-k*Y+k*(k-1)*p;eta=r-Y-p;s=(2*u+1)**2/4-E
                delta=H-1+1/(4*u)-Y-(H-m)*p
                check(min(xi,eta,s,delta)>=0 and u*delta==s+xi+t*eta,'cycle slack decomposition off optimum')

def cost(a,b):
    if a==b==2:return 2
    return int(a!=b)

def verify_neutral():
    rng=random.Random(25)
    for m in (3,5,7):
        for _ in range(10):
            # Arbitrary rational marginal data with sum h < 1, not assumed metric-realizable.
            h=[F(rng.randrange(0,10),100) for i in range(m)]
            A=[(1-h[i])*F(rng.randrange(11),10) for i in range(m)]
            B=[1-h[i]-A[i] for i in range(m)]
            subsets={():1-sum(h)+sum(h[i]*h[j] for i,j in combinations(range(m),2))}
            subsets.update({(i,):h[i]*(1-sum(h[j] for j in range(m) if j!=i)) for i in range(m)})
            subsets.update({(i,j):h[i]*h[j] for i,j in combinations(range(m),2)})
            check(sum(subsets.values())==1 and min(subsets.values())>=0,'neutral subset probabilities')
            marg=Counter(); pairs=Counter(); total=F(0); loss=F(0); ecost=F(0)
            for N,pN in subsets.items():
                if not pN: continue
                rest=[i for i in range(m) if i not in N]
                for vals in product((0,1),repeat=len(rest)):
                    X=[2]*m; prob=pN
                    for i,c in zip(rest,vals):
                        X[i]=c;prob*=(A[i] if c==0 else B[i])/(1-h[i])
                    if not prob: continue
                    total+=prob
                    for i,x in enumerate(X):marg[i,x]+=prob
                    for i,j in combinations(range(m),2):pairs[i,j,X[i],X[j]]+=prob
                    c=sum(cost(X[i],X[(i+1)%m]) for i in range(m))
                    l=m-1+len(N)-c
                    check(l>=0,'deterministic odd-cycle loss')
                    if len(N)==1:
                        i=N[0]; path=[X[(i+j)%m] for j in range(1,m)]
                        check((l==0)==all(a!=b for a,b in zip(path,path[1:])),'singleton alternating equivalence')
                    loss+=prob*l;ecost+=prob*c
            check(total==1,'label probability sums')
            M=[(A[i],B[i],h[i]) for i in range(m)]
            for i in range(m):
                for c in range(3):check(marg[i,c]==M[i][c],'label marginals')
            for i,j in combinations(range(m),2):
                for a,b in product(range(3),repeat=2):
                    check(pairs[i,j,a,b]==M[i][a]*M[j][b],'pairwise independence')
            expcost=sum((1-A[i])*(1-B[(i+1)%m])+(1-B[i])*(1-A[(i+1)%m]) for i in range(m))
            check(ecost==expcost and loss==m-1+sum(h)-ecost,'expected loss identity')

def verify_round_constants():
    eps=F(60,10**6)
    check(F(1,9)+2*eps<F(1,8),'anchor rounding threshold')
    check((F(99,100)-F(1,4)-F(2,1000))/2>F(1,4),'third color threshold')
    check(F(7,135)>F(1,20),'singleton probability threshold')
    check(F(1,4)-F(1,10**6)>F(1,5),'neutral mass threshold')
    for u in (F(100),F(10001,100),F(201),F(1000000000)):
        theta=1/(10**6*u)
        check((u+1+1/(4*u)-theta)/(u+2)>=F(99,100),'diameter bound')
        check(u/(u-1)<=2,'row slack bound')
        for labels in product(range(3),repeat=3):
            p,_=pq(u);Y=sum(metric(labels[i],labels[(i+1)%3],u) for i in range(3))
            delta=u+1+1/(4*u)-Y-(u-1)*p
            check((delta<=theta)==(len(set(labels))==3),'good triangles in exact profile')

def canon(e):return tuple(sorted(e))
def cycles_edges(c):return [canon((c[i],c[(i+1)%len(c)])) for i in range(len(c))]

def maxcut(n,w):
    return max(sum(w[e] for e in w if c[e[0]]!=c[e[1]]) for c in product((0,1),repeat=n))

def bestcut(n,w):
    return max(product((0,1),repeat=n),key=lambda c:sum(w[e] for e in w if c[e[0]]!=c[e[1]]))

def pair_totals(edges,labels):
    totals=[F(0)]*3; pair_index={(0,1):0,(0,2):1,(1,2):2}
    for (a,b),w in edges.items():
        if labels[a]!=labels[b]:totals[pair_index[canon((labels[a],labels[b]))]]+=w
    return tuple(totals)

def verify_subdivisions():
    cases=[
      ('triangle',3,{e:F(1) for e in cycles_edges([0,1,2])},[([0,1,2],F(1))]),
      ('weighted triangle',3,{(0,1):F(2),(1,2):F(3),(0,2):F(4)},[([0,1,2],F(2))]),
      ('pentagon',5,{e:F(1) for e in cycles_edges(list(range(5)))},[(list(range(5)),F(1))]),
      ('K4',4,{e:F(1) for e in combinations(range(4),2)},[(list(c),F(1,2)) for c in combinations(range(4),3)]),
      ('bowtie',5,{e:F(1) for c in ([0,1,2],[0,3,4]) for e in cycles_edges(c)},[([0,1,2],F(1)),([0,3,4],F(1))]),
      ('disjoint triangles',6,{e:F(1) for c in ([0,1,2],[3,4,5]) for e in cycles_edges(c)},[([0,1,2],F(1)),([3,4,5],F(1))]),
      ('square with diagonal',4,{e:F(1) for e in cycles_edges([0,1,2,3])+[(0,2)]},[([0,1,2],F(1))])]
    examples=[]
    for name,n,w,pack in cases:
        W0=sum(w.values()); b=W0-maxcut(n,w); labels0=bestcut(n,w)
        loads=Counter()
        for c,l in pack:
            for e in cycles_edges(c):loads[e]+=l
        check(sum(l for c,l in pack)==b and all(loads[e]<=w[e] for e in loads),'base packing optimality')
        for L in (3,5,7):
            P=F(2*n)*W0; W=L*W0+P;u=W/b-2
            check(all(L*len(c)<2*W/b-3 for c,l in pack),'strict packing lengths')
            labels=list(labels0); edges={}; lifts={}
            for (a,z),weight in w.items():
                path=[a]+list(range(len(labels),len(labels)+L-1))+[z]
                seq=[labels0[a]]
                for j in range(1,L):
                    if labels0[a]==labels0[z] and j==1:seq.append(2)
                    elif seq[-1]==2:seq.append(1-labels0[a])
                    else:seq.append(1-seq[-1])
                seq.append(labels0[z]); labels.extend(seq[1:-1]);
                check(all(x!=y for x,y in zip(seq,seq[1:])),'proper lifted coloring')
                lifts[a,z]=path
                for x,y in zip(path,path[1:]):edges[canon((x,y))]=weight
            # One weighted edge is equivalent to AB-colored bipartite padding.
            edges[len(labels),len(labels)+1]=P;labels.extend([0,1])
            check(sum(edges.values())==W and pair_totals(edges,labels)==(W-2*b,b,b),'balanced subdivision pair weights')
            p,q=pq(u); val=sum(v*metric(labels[e[0]],labels[e[1]],u) for e,v in edges.items()); B=W-b+b*b/(4*(W-2*b))
            check(val==B==omega(W-2*b,b,b),'subdivision exact exponent certificate')
            if L==3:examples.append({'base':name,'n':n,'edges':len(w),'W':str(W),'b':str(b),'maximum_cut':str(W-b),'conditional_exact_exponent':str(B),'padding_weight':str(P)})
    return examples

def verify_small_graphs():
    # Enumerate attainable three-block edge totals for every labeled simple graph on four vertices.
    n=4; all_edges=list(combinations(range(n),2)); examples=[]
    idx={(0,1):0,(0,2):1,(1,2):2}
    def triangle_counts(colors):
        tot=[0,0,0]
        for a,b in combinations(colors,2):
            if a!=b:tot[idx[canon((a,b))]]+=1
        return tuple(tot)
    for mask in range(1,1<<len(all_edges)):
        edges=[e for i,e in enumerate(all_edges) if mask>>i&1];m=len(edges);u=100+m*m;P=m*(u-1)
        M=2*m+P;B=F(M)+F(m,4*u);C3=0; best=F(0)
        for c in product(range(3),repeat=n):
            C3=max(C3,sum(c[a]!=c[b] for a,b in edges))
            states={(0,0,0)}
            for a,b in edges:
                add={triangle_counts((c[a],c[b],z)) for z in range(3)}
                states={tuple(x+y for x,y in zip(s,t)) for s in states for t in add}
            for s in states:
                # Padding can be monochromatic or cross any pair; only increases omega.
                for i in range(3):
                    v=list(s);v[i]+=P
                    best=max(best,omega(*v))
        check(M<=best<=B-F(m-C3,10**6*u),'three-block values satisfy quantitative gap')
        check((best==B)==(C3==m),'three-block saturation iff three-colorable')
        if mask in (7, 63): examples.append({'edges':edges,'max3cut':C3,'m':m,'u':u,'known_maxcut':M,'three_block_lower':str(best),'conditional_upper':str(B-F(m-C3,10**6*u)),'envelope':str(B)})
    return examples

if __name__=='__main__':
    verify_mass();verify_neutral();verify_round_constants()
    examples=verify_subdivisions();small=verify_small_graphs()
    data={'checks':dict(sorted(counts.items())),'total_assertions':sum(counts.values()),'status':'passed','planar_subdivision_examples':examples,'triangle_expansion_examples':small,
          'scope':'Finite rational checks of identities, constants and certificates. No unknown asymptotic ranks or spectral points are computed; no upstream theorem is certified.'}
    (HERE/'verification.json').write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps(data,indent=2))
