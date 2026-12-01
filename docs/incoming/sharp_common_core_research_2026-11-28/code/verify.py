#!/usr/bin/env python3
"""Exact finite checks for sharp common-core stability.

Uses finite-field Gaussian elimination. This is supplementary verification,
not a formal proof of the universally quantified theorem.
"""
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path
import random

def basis(rows,p,n):
    a=[list(r) for r in rows if any(x%p for x in r)]
    a=[[x%p for x in r] for r in a]
    k=0
    for j in range(n):
        z=next((i for i in range(k,len(a)) if a[i][j]),None)
        if z is None: continue
        a[k],a[z]=a[z],a[k]
        inv=pow(a[k][j],-1,p)
        a[k]=[(x*inv)%p for x in a[k]]
        for i in range(len(a)):
            if i!=k and a[i][j]:
                q=a[i][j]
                a[i]=[(x-q*y)%p for x,y in zip(a[i],a[k])]
        k+=1
    return tuple(tuple(r) for r in a[:k])

def orthogonal(rows,p,n):
    b=basis(rows,p,n)
    piv=[next(j for j,x in enumerate(r) if x) for r in b]
    free=[j for j in range(n) if j not in piv]
    out=[]
    for j in free:
        v=[0]*n;v[j]=1
        for row,k in zip(b,piv):v[k]=-row[j]%p
        out.append(v)
    return basis(out,p,n)

def join(family,p,n):return basis([r for h in family for r in h],p,n)
def meet(family,p,n):return orthogonal(join([orthogonal(h,p,n) for h in family],p,n),p,n)

def contained(v,rows,p,n):
    return len(basis(list(rows)+[v],p,n))==len(rows)

def all_subspaces(p,n):
    # Closure under adding every vector; canonical reduced row-echelon bases.
    vectors=list(product(range(p),repeat=n))
    seen={()}
    queue=[()]
    for h in queue:
        for v in vectors:
            h2=basis(list(h)+[v],p,n)
            if h2 not in seen:
                seen.add(h2);queue.append(h2)
    return sorted(seen,key=lambda x:(len(x),x))

def constants(edges):
    m=len(edges);a=len(edges[0]);v=len(set().union(*map(set,edges)))
    mu=Fraction(m-1,v-a)
    prop=Fraction(0)
    for mask in range(1,1<<m):
        sz=mask.bit_count()
        if sz<2 or sz==m:continue
        verts=set().union(*(set(edges[i]) for i in range(m) if mask>>i&1))
        prop=max(prop,Fraction(sz-1,len(verts)-a))
    assert prop<mu
    return mu,prop

def optimal_repair(hs,p,n):
    """Return (common-core basis, repaired bases, private bases).

    Each input is an iterable of row vectors over GF(p); p must be prime.
    Uses a common-core-first greedy basis of the total observation space.
    """
    hs=[basis(h,p,n) for h in hs]
    cspace=meet(hs,p,n)
    w=cspace
    private=[[] for _ in hs]
    for i,h in enumerate(hs):
        for x in h:
            if not contained(x,w,p,n):
                private[i].append(x)
                w=basis(list(w)+[x],p,n)
    repaired=[basis(list(cspace)+p0,p,n) for p0 in private]
    return cspace,repaired,private

def verify_arrangement(edges,hs,p,n,mu,prop):
    m=len(edges);a=len(edges[0]);vertices=sorted(set().union(*map(set,edges)))
    k=join(hs,p,n);cspace=meet(hs,p,n);c=len(cspace)
    kv={v:join([h for e,h in zip(edges,hs) if v in e],p,n) for v in vertices}
    red=sum(map(len,hs))-len(k)
    delta=sum(map(len,kv.values()))-a*len(k)
    slack=mu*delta-red
    deletion=red-(m-1)*c
    assert slack>=0 and deletion>=0
    assert deletion*(mu-prop)<=prop*slack
    assert red<=prop*delta+(m-1-prop*(len(vertices)-a))*c

    # Explicit nested-intersection flag.
    prefixes=[];j=hs[0]
    for h in hs:
        j=meet([j,h],p,n);prefixes.append(j)
    w=();flag=[]
    for h in list(reversed(prefixes))+list(hs):
        for x in h:
            if not contained(x,w,p,n):
                fs=[i for i,h0 in enumerate(hs) if contained(x,join([h0,w],p,n),p,n)]
                us=[v for v,h0 in kv.items() if contained(x,join([h0,w],p,n),p,n)]
                assert fs
                assert set().union(*(set(edges[i]) for i in fs)).issubset(us)
                flag.append((len(fs),len(us)))
                w=basis(list(w)+[x],p,n)
    assert w==k
    assert sum(f==m for f,u in flag)==c
    assert all(f==m for f,u in flag[:c])
    assert all(f<m for f,u in flag[c:])
    assert sum(f-1 for f,u in flag)==red
    assert sum(u-a for f,u in flag)==delta

    # Core-preserving optimal repair and spanning certificate.
    actualcore,repaired,private=optimal_repair(hs,p,n)
    assert actualcore==cspace
    w=join(repaired,p,n)
    assert w==k
    assert sum(map(len,private))+c==len(k)
    assert sum(len(h)-len(hp) for h,hp in zip(hs,repaired))==deletion
    assert meet(repaired,p,n)==cspace

def verify_fractional_partition(hs,sets,weights,p,n):
    m=len(hs)
    assert all(sum(w for s,w in zip(sets,weights) if i in s)==1 for i in range(m))
    excess=lambda f:sum(w for s,w in zip(sets,weights) if set(s)&set(f))-1
    b=excess(range(m));a=Fraction(m-1,b)
    ap=Fraction(0)
    for z in range(2,m):
        for f in combinations(range(m),z):
            assert excess(f)>0
            ap=max(ap,Fraction(z-1,excess(f)))
    assert ap<a
    c,repair,private=optimal_repair(hs,p,n)
    k=join(hs,p,n);red=sum(map(len,hs))-len(k)
    gap=sum(w*len(join([hs[i] for i in s],p,n)) for s,w in zip(sets,weights))-len(k)
    d=red-(m-1)*len(c)
    assert d<=ap*(gap-b*len(c))
    assert d*(a-ap)<=ap*(a*gap-red)
    assert sum(len(h)-len(hp) for h,hp in zip(hs,repair))==d
    return a,ap

def graph_source_certificate():
    faces=[(0,1,3),(0,1,9),(0,2,3),(0,2,9),
      (1,3,10),(1,7,10),(1,7,12),(1,9,12),(2,3,4),(2,4,9),
      (3,4,11),(3,10,11),(4,8,9),(4,8,11),(5,6,7),(5,6,11),
      (5,7,10),(5,10,11),(6,7,12),(6,8,11),(6,8,12),(8,9,12)]
    edges=sorted(set(tuple(sorted(e)) for f in faces for e in combinations(f,2)))
    assert len(edges)==33
    maxedges={}
    for mask in range(1<<13):
        s=mask.bit_count()
        if s<3:continue
        ne=sum((mask>>u&1)*(mask>>v&1) for u,v in edges)
        maxedges[s]=max(maxedges.get(s,0),ne)
    assert [maxedges[s] for s in range(3,13)]==[3,5,8,11,13,16,19,22,26,29]
    mu=Fraction(32,11);prop=Fraction(31,11)
    for s in range(3,13):assert Fraction(maxedges[s]-1,s-2)<prop
    # Full vertex support with at least one deleted edge has <=32 edges.
    assert Fraction(32-1,13-2)==prop<mu
    return {"vertices":13,"edges":[list(e) for e in edges],
      "subsets_checked":8192,"max_induced_edges_by_vertex_count":maxedges,
      "mu":str(mu),"mu_proper":str(prop),"repair_coefficient":"31",
      "all_proper_maximizers":"Any one-edge deletion from the full graph."}

def main():
    results={}
    tri=[(0,1),(0,2),(1,2)]
    mu,prop=constants(tri)
    for p,n in [(2,2),(2,3)]:
        spaces=all_subspaces(p,n)
        count=0
        for hs in product(spaces,repeat=3):
            verify_arrangement(tri,hs,p,n,mu,prop);count+=1
        results[f"triangle_GF{p}_dim{n}"]={"subspaces":len(spaces),"arrangements":count}
    rng=random.Random(20261128)
    graphs={
      "K4":list(combinations(range(4),2)),
      "C5":[(i,(i+1)%5) for i in range(5)],
      "3_uniform_tetrahedron":list(combinations(range(4),3)),
    }
    count=0
    for name,edges in graphs.items():
        mu,prop=constants(edges)
        for p,n in [(2,5),(3,4),(5,4)]:
            for _ in range(100):
                hs=[basis([[rng.randrange(p) for j in range(n)] for i in range(rng.randrange(n+1))],p,n) for e in edges]
                verify_arrangement(edges,hs,p,n,mu,prop);count+=1
        results[name]={"mu":str(mu),"mu_proper":str(prop),
          "repair_coefficient":str(prop/(mu-prop)),"random_arrangements":300}

    # Sharpness certificates for every proper maximizing edge support.
    sharp=0
    for name,edges in {"K3":tri,**graphs}.items():
        mu,prop=constants(edges)
        for mask in range(1,1<<len(edges)):
            z=mask.bit_count()
            if z<2 or z==len(edges):continue
            vs=set().union(*(set(edges[i]) for i in range(len(edges)) if mask>>i&1))
            if Fraction(z-1,len(vs)-len(edges[0]))!=prop:continue
            hs=[((1,),) if mask>>i&1 else () for i in range(len(edges))]
            verify_arrangement(edges,hs,2,1,mu,prop)
            assert Fraction(z-1,1)/(mu*(len(vs)-len(edges[0]))-(z-1))==prop/(mu-prop)
            sharp+=1
    results["sharpness_certificates"]=sharp
    results["source_graph"]=graph_source_certificate()

    # Arbitrary rational fractional partition, not presented as uniform incidence.
    covers=[
      (list(combinations(range(4),2)),[Fraction(1,3)]*6),
      ([(0,1),(2,3),(0,2),(1,3)],[Fraction(2,5),Fraction(2,5),Fraction(3,5),Fraction(3,5)])]
    fp=[]
    for sets,weights in covers:
        for p,n in [(2,4),(3,4),(5,4)]:
            for _ in range(100):
                hs=[basis([[rng.randrange(p) for j in range(n)] for i in range(rng.randrange(n+1))],p,n) for e in range(4)]
                a,ap=verify_fractional_partition(hs,sets,weights,p,n)
        fp.append({"sets":sets,"weights":list(map(str,weights)),"A":str(a),"A_proper":str(ap),"coefficient":str(ap/(a-ap)),"arrangements":300})
    results["fractional_partition_checks"]=fp

    # Explicit sharp repair example: K4, one common bit, one bit on five edges,
    # and a private bit on the remaining edge. All six inputs have dimension 2.
    e1=(1,0,0);e2=(0,1,0);e3=(0,0,1)
    hs=[basis([e1,e2] if i<5 else [e1,e3],2,3) for i in range(6)]
    assert all(len(h)==2 for h in hs)
    c,repair,private=optimal_repair(hs,2,3)
    verify_arrangement(graphs["K4"],hs,2,3,Fraction(5,2),Fraction(2))
    example={"field":2,"ambient_dimension":3,"edge_order":graphs["K4"],"input_bases":hs,"common_core_basis":c,"repaired_bases":repair,"private_bases":private,"R":9,"Delta":4,"c":1,"slack":"1","optimal_deletion_cost":4}
    data_dir=Path(__file__).resolve().parents[1]/"data"
    data_dir.mkdir(parents=True,exist_ok=True)
    (data_dir/"repair_example.json").write_text(json.dumps(example,indent=2)+"\n")
    results["status"]="All exact checks passed."
    out=data_dir/"verification_results.json"
    out.write_text(json.dumps(results,indent=2)+"\n")
    print(json.dumps(results,indent=2))
if __name__=="__main__":main()

