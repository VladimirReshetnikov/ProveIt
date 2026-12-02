#!/usr/bin/env python3
"""Exact finite reference checks. Not a fast multiplication implementation."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
from math import comb

RNG = Random(20261202)

def zero(n,m): return [[F(0) for _ in range(m)] for _ in range(n)]
def eye(n):
    a=zero(n,n)
    for i in range(n): a[i][i]=F(1)
    return a
def transpose(a): return list(map(list,zip(*a)))
def add(a,b): return [[x+y for x,y in zip(u,v)] for u,v in zip(a,b)]
def scale(a,c): return [[c*x for x in r] for r in a]
def mul(a,b):
    out=zero(len(a),len(b[0]))
    for i,row in enumerate(a):
        for l,x in enumerate(row):
            if x:
                for j,y in enumerate(b[l]):
                    if y: out[i][j]+=x*y
    return out
def sub(a,rs,cs): return [[a[i][j] for j in cs] for i in rs]
def trace(a): return sum(a[i][i] for i in range(len(a)))

def inv_det(a):
    n=len(a); a=[list(map(F,row))+r for row,r in zip(a,eye(n))]; det=F(1)
    for j in range(n):
        p=next(i for i in range(j,n) if a[i][j])
        if p!=j: a[p],a[j]=a[j],a[p]; det=-det
        x=a[j][j]; det*=x; a[j]=[v/x for v in a[j]]
        for i in range(n):
            if i!=j and a[i][j]:
                x=a[i][j]; a[i]=[u-x*v for u,v in zip(a[i],a[j])]
    return [r[n:] for r in a],det

def lap(n,edges,weights):
    a=zero(n,n)
    for (i,j),w in zip(edges,weights):
        a[i][i]+=w; a[j][j]+=w; a[i][j]-=w; a[j][i]-=w
    return a

def graph_chain(d,m,extra=0):
    b=6*d+1; n=b*m+extra
    edges=[]; bags=[]
    for j in range(m):
        s=j*b
        if j: edges.append((s-b,s)); bags.append([s-b,s])
        bags.append(list(range(s,s+b)))
        edges+=list(combinations(range(s,s+b),2))
    tail=(m-1)*b
    for v in range(b*m,n):
        edges.append((tail,v)); bags.append([tail,v]); tail=v
    return n,edges,bags

def random_matrix(d): return [[F(RNG.randrange(-3,4)) for _ in range(d)] for _ in range(d)]

def create_s(x,y,z):
    d=len(x); s=zero(3*d,3*d)
    for a,b,t in ((0,1,x),(1,2,y),(2,0,z)):
        for i,j in product(range(d),repeat=2): s[a*d+i][b*d+j]=s[b*d+j][a*d+i]=t[i][j]
    return s

def jetmul(a,b):
    return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(4)]
def jetsum(a,b): return [x+y for x,y in zip(a,b)]
def jetsub(a,b): return [x-y for x,y in zip(a,b)]
def jetdiv(a,b):
    q=[]
    for i in range(4): q.append((a[i]-sum(b[j]*q[i-j] for j in range(1,i+1)))/b[0])
    return q

def det_jet(a,b):
    """Truncated Gaussian elimination, independent of trace coefficient identities."""
    n=len(a); c=[[[a[i][j],b[i][j],F(0),F(0)] for j in range(n)] for i in range(n)]; det=[F(1),F(0),F(0),F(0)]
    for i in range(n):
        p=c[i][i]; assert p[0]>0; det=jetmul(det,p)
        for r in range(i+1,n):
            if any(c[r][i]):
                q=jetdiv(c[r][i],p)
                for j in range(i+1,n): c[r][j]=jetsub(c[r][j],jetmul(q,c[i][j]))
    return det

def inv_jet(a,b):
    inv,_=inv_det(a); step=scale(mul(inv,b),-1); out=[inv]
    for _ in range(3): out.append(mul(step,out[-1]))
    return out

def mat_jet_mul(a,b):
    n=len(a[0]); out=[]
    for i in range(4):
        c=zero(n,n)
        for j in range(i+1): c=add(c,mul(a[j],b[i-j]))
        out.append(c)
    return out

def resistance(a,i,j): return a[i][i]+a[j][j]-2*a[i][j]

def test_blocks():
    checks=0
    for d,m,extra in [(1,1,0),(1,2,1),(1,3,0),(2,1,1),(2,2,0),(3,1,0)]:
        n,edges,bags=graph_chain(d,m,extra); b=6*d+1
        assert max(map(len,bags))-1==6*d
        assert all(any(i in bag and j in bag for bag in bags) for i,j in edges)
        for i in range(n):
            places=[p for p,bag in enumerate(bags) if i in bag]; assert places==list(range(places[0],places[-1]+1))
        checks+=1
        xs=[random_matrix(d) for _ in range(m)]; ys=[random_matrix(d) for _ in range(m)]; zs=[random_matrix(d) for _ in range(m)]
        ss=[create_s(x,y,z) for x,y,z in zip(xs,ys,zs)]
        slope=[]
        for i,j in edges:
            qi,ri=divmod(i,b); qj,rj=divmod(j,b)
            if qi==qj and qi<m and ri and rj:
                ii,si=divmod(ri-1,2); jj,sj=divmod(rj-1,2)
                slope.append(-F((1-2*si)*(1-2*sj),2)*ss[qi][ii][jj])
            else: slope.append(F(0))
        l0=lap(n,edges,[F(1)]*len(edges)); l1=lap(n,edges,slope)
        assert all(l1[i][i]==0 for i in range(n)); checks+=1
        # Verify unnormalized difference basis; avoids square roots entirely.
        for j,s in enumerate(ss):
            p=zero(n,3*d)
            for i in range(3*d): p[j*b+1+2*i][i]=F(1); p[j*b+2+2*i][i]=F(-1)
            assert mul(l0,p)==scale(p,b); assert mul(l1,p)==mul(p,s); checks+=2
        tri=sum(trace(mul(mul(x,y),z)) for x,y,z in zip(xs,ys,zs))
        for mode in ('shifted','grounded'):
            if mode=='shifted':
                gamma=F(2,7); lam=1+gamma*b; a=add(eye(n),scale(l0,gamma)); c=scale(l1,gamma); offset=0
            else:
                gamma=F(1); lam=F(b); ids=list(range(1,n)); a=sub(l0,ids,ids); c=sub(l1,ids,ids); offset=1
            dj=det_jet(a,c); _,det0=inv_det(a)
            assert dj[0]==det0 and dj[1]==0 and dj[3]/dj[0]==2*(gamma/lam)**3*tri; checks+=3
            ij=inv_jet(a,c); power=ij
            for p in (1,2,3):
                assert trace(power[3])==-6*comb(p+2,3)*gamma**3/lam**(p+3)*tri; checks+=1
                if p<3: power=mat_jet_mul(power,ij)
            for block,(x,y) in enumerate(zip(xs,ys)):
                xy=mul(x,y)
                for i,j in product(range(d),repeat=2):
                    u=block*b+1+2*i-offset; v=block*b+1+2*(2*d+j)-offset
                    val=sum((1-2*s)*(1-2*t)*resistance(ij[2],u+s,v+t) for s,t in product(range(2),repeat=2))
                    assert val==-4*gamma**2/lam**3*xy[i][j]; checks+=1
    print(f'Block-chain construction, determinant jets, inverse powers, and resistance jets: {checks} checks passed.')


def eliminate(a,order):
    """Reference Schur updates over the remaining coordinates."""
    a=[r[:] for r in a]; remain=list(range(len(a))); det=F(1)
    for block in order:
        if not block: continue
        assert set(block)<=set(remain)
        future=[i for i in remain if i not in block]; p=sub(a,block,block); pi,pd=inv_det(p); det*=pd
        if future:
            q=sub(a,block,future); update=mul(mul(transpose(q),pi),q)
            for i,u in enumerate(future):
                for j,v in enumerate(future): a[u][v]-=update[i][j]
        remain=future
    assert not remain
    return det

def components(vertices,edges):
    unseen=set(vertices); adj={v:set() for v in vertices}
    for i,j in edges:
        if i in adj and j in adj: adj[i].add(j);adj[j].add(i)
    out=[]
    while unseen:
        v=unseen.pop(); s=[v];todo=[v]
        while todo:
            u=todo.pop()
            for v in adj[u]&unseen: unseen.remove(v);s.append(v);todo.append(v)
        out.append(s)
    return out

def balanced_order(vertices,edges,bags,K):
    if len(vertices)<=8*K: return [vertices]
    u=len(vertices)
    # For finite tests, search the supplied bags for a balanced separator.
    for bag in bags:
        s=set(vertices)&set(bag); rest=[v for v in vertices if v not in s]; comps=components(rest,edges)
        if max(map(len,comps),default=0)*2<=u: break
    else: raise AssertionError('no centroid separator')
    left=[];right=[]
    for comp in comps:
        (left if 4*len(left)<u else right).extend(comp)
    assert 8*len(left)>=u and 8*len(right)>=u and 8*len(left)<=7*u and 8*len(right)<=7*u
    return balanced_order(left,edges,bags,K)+balanced_order(right,edges,bags,K)+[sorted(s)]

def test_elimination():
    checks=0
    # Include a branching clique-tree pattern as well as path decompositions.
    for n in (9,18,25,37):
        edges=[((v-1)//2,v) for v in range(1,n)]; bags=[[0]]+[[i,j] for i,j in edges]
        w=[F(RNG.randrange(1,7),3) for _ in edges]; a=add(eye(n),lap(n,edges,w)); _,ref=inv_det(a)
        order=balanced_order(list(range(n)),edges,bags,2)
        assert eliminate(a,order)==ref; checks+=1
    for d,m,extra in [(1,1,0),(1,3,1),(1,9,0),(2,2,2)]:
        n,edges,bags=graph_chain(d,m,extra); K=6*d+1
        # All positive, nonuniform weights; batch by last bag occurrence.
        w=[F(RNG.randrange(1,8),4) for _ in edges]; a=add(eye(n),lap(n,edges,w)); _,ref=inv_det(a)
        last={v:max(i for i,bag in enumerate(bags) if v in bag) for v in range(n)}
        seq=sorted(range(n),key=lambda v:(last[v],v)); order=[seq[i:i+K] for i in range(0,n,K)]
        assert eliminate(a,order)==ref; checks+=1
        # Check original frontier size at batch cuts, as required by pathwidth proof.
        seen=set()
        for batch in order:
            seen.update(batch); frontier={v if u in seen else u for u,v in edges if (u in seen)!=(v in seen)}
            assert len(frontier)<=K; checks+=1
    print(f'Balanced separator and pathwidth-batch elimination: {checks} checks passed.')


def test_forests():
    checks=0
    for n,edges in [(3,[(0,1),(1,2),(0,2)]),(4,[(0,1),(1,2),(2,3),(0,3),(0,2)]),(5,[(0,1),(1,2),(2,3),(3,4),(0,4)])]:
        w=[F(i+1,3) for i in range(len(edges))]; a=add(eye(n),lap(n,edges,w)); ai,ad=inv_det(a); bi,bd=inv_det(sub(lap(n,edges,w),list(range(1,n)),list(range(1,n))))
        fp=F(0); tp=F(0); fr=[F(0)]*n; fe=[F(0)]*len(edges); te=[F(0)]*len(edges)
        for mask in range(1<<len(edges)):
            ix=[i for i in range(len(edges)) if mask>>i&1]; es=[edges[i] for i in ix]; cs=components(range(n),es)
            if len(ix)!=n-len(cs): continue # forest iff equality
            weight=F(1)
            for i in ix: weight*=w[i]
            for roots in product(*cs):
                fp+=weight
                for r in roots: fr[r]+=weight
                for i in ix: fe[i]+=weight
            if len(cs)==1:
                tp+=weight
                for i in ix: te[i]+=weight
        assert fp==ad and tp==bd; checks+=2
        for i in range(n): assert fr[i]/fp==ai[i][i]; checks+=1
        for l,(i,j) in enumerate(edges):
            assert fe[l]/fp==w[l]*resistance(ai,i,j); checks+=1
            br=bi[j-1][j-1] if i==0 else (bi[i-1][i-1] if j==0 else resistance(bi,i-1,j-1))
            assert te[l]/tp==w[l]*br; checks+=1
    print(f'Independent spanning-tree/rooted-forest enumeration and marginal identities: {checks} checks passed.')

if __name__=='__main__':
    test_blocks(); test_elimination(); test_forests()
    print('All finite exact-rational checks passed. No fast upstream algorithm or rank bound was tested.')
