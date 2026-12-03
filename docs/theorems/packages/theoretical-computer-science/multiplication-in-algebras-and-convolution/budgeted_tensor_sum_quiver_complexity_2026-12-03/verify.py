#!/usr/bin/env python3
"""Exact finite checks of the budget and path-compilation reductions.
No external libraries; no implementation of the assumed fast MM algorithms.
"""
from fractions import Fraction as F
from itertools import combinations, product
import json, random, math
from pathlib import Path


def omega(x, y, z):
    u,v,w=sorted(map(F,(x,y,z)),reverse=True)
    return u+v+(max(F(0),(u+v)*w-u*v)**2/(4*u*v*w) if w else 0)


def solve(rows, rhs):
    """Exact Gaussian elimination; None if singular."""
    n=len(rows); a=[list(map(F,row))+[F(b)] for row,b in zip(rows,rhs)]
    for i in range(n):
        pivot=next((j for j in range(i,n) if a[j][i]),None)
        if pivot is None:return None
        a[i],a[pivot]=a[pivot],a[i]
        p=a[i][i]; a[i]=[x/p for x in a[i]]
        for j in range(n):
            if j!=i:
                p=a[j][i]
                if p:a[j]=[x-p*y for x,y in zip(a[j],a[i])]
    return tuple(row[-1] for row in a)


def vertices(rows, rhs, n):
    """Nonnegative polytope, exact enumeration of independent active sets."""
    rows=[tuple(map(F,row)) for row in rows]+[tuple(-int(i==j) for i in range(n)) for j in range(n)]
    rhs=list(map(F,rhs))+[F(0)]*n
    out=set()
    for idx in combinations(range(len(rows)),n):
        v=solve([rows[i] for i in idx],[rhs[i] for i in idx])
        if v is not None and all(sum(a*b for a,b in zip(row,v))<=r for row,r in zip(rows,rhs)):
            out.add(v)
    assert out
    return sorted(out)

ROWS=((0,2,0),(1,1,0),(0,1,1),(1,0,1))

def frontier(rows, rhs, merge=False):
    if merge:
        assert all(sum(row)<=2 for row in rows)
        return max((omega(*v),v) for v in vertices(rows,rhs,3))
    return max((v[0]+omega(*v[1:]),v) for v in vertices([(1,*row) for row in rows],rhs,4))


def phase(sigma,tau):
    h=F(sigma)/2; tau=F(tau)
    if tau<=1-h:return h+tau
    if tau<=1-h*h:return F(1)
    return 1+(tau-1+h*h)**2/(4*h*(1-h)*(tau-1+h))


def check_polytope():
    checks=0
    for i,j in product(range(21),repeat=2):
        s,t=F(i,20),F(j,20)
        val,_=frontier(ROWS,(s,1,1,t),True)
        assert val==phase(s,t),(s,t,val,phase(s,t))
        checks+=1
    rng=random.Random(8392)
    other=0
    for _ in range(95):
        # Four degree-two resource budgets, plus optional moment and count rows.
        rows=list(ROWS)
        if rng.randrange(2):rows.append((0,0,0))
        if rng.randrange(2):rows.append(tuple(F(rng.randrange(3),4) for _ in range(3)))
        b=[F(rng.randrange(0,25),8) for _ in rows]
        v4,w4=frontier(rows,b)
        v3,w3=frontier(rows,b,True)
        assert v4==v3,(rows,b,v4,v3)
        other+=1
    # With higher-degree resources multiplicities can genuinely matter.
    rows=((4,0,0),(0,4,0),(0,0,4)); b=(1,1,1)
    val,v=frontier(rows,b)
    assert val==1 and v==(F(1),F(0),F(0),F(0))
    assert max(omega(*p) for p in vertices(rows,b,3))==F(9,16)
    return {'exact_symmetric_phase_checks':checks,'exact_consolidation_checks':other,
            'higher_degree_multiplicity_example':{'with_multiplicity':str(val),'single_product':str(F(9,16))}}

# Path = tuple of edge indices, with a separate start vertex for empty paths.
def paths(d,edges,H):
    layers=[[(i,()) for i in range(len(d))]]
    def end(p):return edges[p[1][-1]][1] if p[1] else p[0]
    for l in range(H):
        layers.append([(p[0],p[1]+(e,)) for p in layers[-1] for e,(i,j) in enumerate(edges) if end(p)==i])
    return layers,end


def mm(A,B,p):
    return [[sum(a*b for a,b in zip(row,col))%p for col in zip(*B)] for row in A]


def zero(a,b):return [[0]*b for _ in range(a)]

def add(A,B,p):return [[(a+b)%p for a,b in zip(ar,br)] for ar,br in zip(A,B)]


def check_quivers():
    rng=random.Random(89343)
    graphs=[([1,2,1],[(0,1),(0,1),(1,2),(1,2)],2),
            ([2],[(0,0)],5),([1,2],[(0,1),(1,0),(1,1)],3),
            ([2,1,2],[],3),([1,1],[(0,0),(0,0),(0,1)],4)]
    for _ in range(45):
        n=rng.randrange(1,5); d=[rng.randrange(1,4) for _ in range(n)]
        e=[(rng.randrange(n),rng.randrange(n)) for _ in range(rng.randrange(0,6))]
        graphs.append((d,e,rng.randrange(1,5)))
    split_checks=entries=associativity=0
    for d,edges,H in graphs:
        layers,end=paths(d,edges,H)
        allp=[r for layer in layers for r in layer]
        dims=[sum(d[r[0]]*d[end(r)] for r in layer) for layer in layers]
        for prime in (2,3,5):
            def sample():return {r:[[rng.randrange(prime) for _ in range(d[end(r)])] for _ in range(d[r[0]])] for r in allp}
            X,Y,Z=sample(),sample(),sample()
            def naive(U,V):
                O={}
                for r in allp:
                    acc=zero(d[r[0]],d[end(r)])
                    for a in range(len(r[1])+1):
                        left=(r[0],r[1][:a]);right=(end(left),r[1][a:])
                        acc=add(acc,mm(U[left],V[right],prime),prime)
                    O[r]=acc
                return O
            full={r:zero(d[r[0]],d[end(r)]) for r in allp}
            for a in range(H+1):
                for b in range(H-a+1):
                    O={}; Ls=Rs=ins1=ins2=outs=0
                    for i in range(len(d)):
                        left=[r for r in layers[a] if end(r)==i]
                        right=[r for r in layers[b] if r[0]==i]
                        if not left or not right:continue
                        L=sum(d[r[0]] for r in left); R=sum(d[end(r)] for r in right)
                        ins1+=L*d[i];ins2+=d[i]*R;outs+=L*R;Ls+=d[i]**2
                        XX=[row for r in left for row in X[r]]
                        YY=[[v for r in right for v in Y[r][j]] for j in range(d[i])]
                        ZZ=mm(XX,YY,prime)
                        row0=0
                        for r in left:
                            col0=0
                            for q in right:
                                p=(r[0],r[1]+q[1]); assert p not in O
                                M=[row[col0:col0+d[end(q)]] for row in ZZ[row0:row0+d[r[0]]]]
                                assert M==mm(X[r],Y[q],prime)
                                O[p]=M;col0+=d[end(q)]
                            row0+=d[r[0]]
                    assert set(O)==set(layers[a+b]);assert outs==dims[a+b]
                    assert ins1<=dims[a] and ins2<=dims[b] and Ls<=dims[0]
                    for r,M in O.items():full[r]=add(full[r],M,prime)
                    entries+=outs;split_checks+=1
            assert full==naive(X,Y)
            assert naive(naive(X,Y),Z)==naive(X,naive(Y,Z))
            associativity+=1
    return {'quivers':len(graphs),'prime_fields':3,'layer_products_checked':split_checks,
            'output_coordinates_checked':entries,'full_product_and_associativity_checks':associativity}


def main():
    report={'status':'PASS','polytope':check_polytope(),'path_compiler':check_quivers(),
            'scope':'Exact rational and finite-field regression tests only; no verification of imported exponent or asymptotic runtime.'}
    print(json.dumps(report,indent=2))
    Path(__file__).with_name('verification.json').write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__':main()
