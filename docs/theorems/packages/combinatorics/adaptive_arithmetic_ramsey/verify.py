#!/usr/bin/env python3
"""Exact finite checks for the exceptional k=3,4 geometry; no dependencies."""
from fractions import Fraction as Q
from itertools import product, combinations


def slopes(k):
    return [tuple(Q(j-i,h) for j in range(k))
            for h in range(1,k) for i in range(k-h)]


def vadd(a,b): return tuple(x+y for x,y in zip(a,b))
def vsub(a,b): return tuple(x-y for x,y in zip(a,b))
def smul(c,a): return tuple(c*x for x in a)


def exceptional_four():
    ss=slopes(4)
    counts=[]
    for A in ss:
        row=[]
        for B in ss:
            seen={}
            for b,c in product(sorted(set(A)-{0,1}),sorted(set(B)-{0,1})):
                if b==c: continue  # cannot meet old line
                u=(Q(0),b)
                v=(1-c,c)
                for i,j in product(range(4),repeat=2):
                    if i==j: continue
                    points=[vadd(u,smul(Q(l-i,j-i),vsub(v,u))) for l in range(4)]
                    old=[l for l in range(4) if points[l][1]==0]
                    if len(old)!=1: continue
                    h,=set(range(4))-{i,j,old[0]}
                    E=points[h]
                    if E[1]==0 or E[0]==0 or sum(E)==1: continue
                    # E must be outside the old line and the two witness lines.
                    seen.setdefault(E,set()).add((b,c))
            assert all(len(pairs)==1 for pairs in seen.values()), (A,B,seen)
            row.append(len(seen))
        counts.append(row)
    print('k=4: six normalized slope sets:')
    for a in ss: print(' ', ', '.join(str(x) for x in a))
    print('Numbers of distinct admissible extra points, per ordered slope pair:')
    for row in counts: print(' ', ' '.join(map(str,row)))
    print('All 36 cases: no extra point supports two distinct cross-lines.')
    return counts


def exceptional_three():
    S={Q(-1),Q(1,2),Q(2)}
    admissible=S
    assert not any(b/c in admissible for b,c in product(S,repeat=2))
    print('k=3: all nine ordered nontrivial slope ratios exclude a cross-line.')


def progressions(vertices,k):
    vs=sorted(vertices); s=set(vs)
    return [tuple(a+i*d for i in range(k)) for a,b in combinations(vs,2)
            if all(a+i*(b-a) in s for i in range(k)) for d in [b-a]]


def pairs(A): return list(combinations(A,2))


def peel(F):
    """Return selected edges and unpeeled core; edges are valid iff core empty."""
    F=list(F); chosen=set()
    while F:
        incid={}
        for A in F:
            for e in pairs(A): incid.setdefault(e,set()).add(A)
        V=sorted({x for A in F for x in A})
        safe=None
        for A in F:
            for x,y in pairs(A):
                dangerous=False
                for z in V:
                    if z in (x,y): continue
                    Bs=incid.get(tuple(sorted((x,z))),set())-{A}
                    Cs=incid.get(tuple(sorted((y,z))),set())-{A}
                    if any(B!=C for B in Bs for C in Cs):
                        dangerous=True; break
                if not dangerous:
                    safe=(A,(x,y)); break
            if safe: break
        if safe is None: return chosen,F
        A,e=safe; chosen.add(e); F.remove(A)
    return chosen,F


def verify_peeling():
    # Exhaust all subsets of [1,10], k=3,4,5; validate successful peels.
    success=stuck=0
    for k in (3,4,5):
        for mask in range(1<<10):
            V=[i+1 for i in range(10) if (mask>>i)&1]
            F=progressions(V,k)
            edges,core=peel(F)
            if core: stuck+=1; continue
            success+=1
            assert all(any(e in edges for e in pairs(A)) for A in F)
            assert not any(all(e in edges for e in pairs(T)) for T in combinations(V,3))
    print(f'Peeling checked on {success+stuck} instances: {success} complete, {stuck} cores.')

if __name__=='__main__':
    exceptional_three()
    exceptional_four()
    verify_peeling()
