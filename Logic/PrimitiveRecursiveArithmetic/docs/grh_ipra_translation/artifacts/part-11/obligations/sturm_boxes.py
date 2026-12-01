"""Exact rectangle tests for compressed Dirichlet L-function models through height 32.

Python 3.10+, standard library. Run without -O. No zeros or character lists as input.
Optional --quick exercises a handful of genuine cells before the full replay.
"""
from fractions import Fraction as Q
from math import gcd
from functools import reduce
from collections import Counter
import sys
import model32 as source

# Disk in w coordinates covering both rectangular cells, since |w|<=sqrt(2).
R = Q(3, 2)
BITS = 64
GAP = 1 << 14


def reduce_model(long):
    costs = [Q(abs(a)+abs(b), source.S)*R**k for k,(a,b) in enumerate(long)]
    tail = sum(costs)
    round_cost = Q(0)
    coeff = []
    shift = source.S.bit_length()-1-BITS
    for k,(a,b) in enumerate(long):
        tail -= costs[k]
        aa,bb = a>>shift,b>>shift
        coeff.append((aa,bb))
        round_cost += Q(abs(a-(aa<<shift))+abs(b-(bb<<shift)),source.S)*R**k
        # Original model error < 2^-20, total then < 2^-19.
        if tail+round_cost <= Q(1,1<<20):
            return coeff
    raise ValueError('precision insufficient')


def trim(p):
    while p and not p[-1]: p.pop()
    return p


def primitive(p):
    p=trim(p)
    if not p: return []
    content=reduce(gcd,p,0)
    return [v//content for v in p]


def neg_rem(a,b):
    """Negative Euclidean remainder multiplied by a positive rational factor."""
    r=a[:]
    while len(r)>=len(b):
        shift=len(r)-len(b)
        # Cancel the leading term by a positive rescaling.
        den=abs(b[-1]); num=r[-1]*(1 if b[-1]>0 else -1)
        factor=gcd(den,num); den//=factor; num//=factor
        r=[den*v for v in r]
        for k,v in enumerate(b): r[shift+k]-=num*v
        r=primitive(r)
    return [-v for v in r]


def variation(s):
    nonzero=[v>0 for v in s if v]
    return sum(a!=b for a,b in zip(nonzero,nonzero[1:]))


def index(b,a):
    """Finite Cauchy index of a/b on [0,1], b nonzero at both ends."""
    first,second=primitive(b[:]),primitive(a[:]); assert first[0] and sum(first)
    left=[]; right=[]
    while first:
        left.append(first[0]); right.append(sum(first))
        first,second=second,neg_rem(first,second) if second else []
    return variation(left)-variation(right)


def restrict(poly,z,v):
    """Return integer coefficients of 4^d 2^BITS P((z+t(v-z))/4)."""
    x,y=z; u,w=v[0]-x,v[1]-y
    a,b=[],[]; power=1
    for ac,bc in reversed(poly):
        aa=[0]*(len(a)+1); bb=aa[:]
        for j,(ar,br) in enumerate(zip(a,b)):
            aa[j]+=x*ar-y*br; bb[j]+=x*br+y*ar
            aa[j+1]+=u*ar-w*br; bb[j+1]+=u*br+w*ar
        aa[0]+=power*ac; bb[0]+=power*bc
        a,b=aa,bb; power*=4
    return a,b,power//4*(1<<BITS)


def modulus_polynomial(a,b,unit):
    p=[0]*(2*len(a)-1)
    for i,(x,y) in enumerate(zip(a,b)):
        for j,(u,v) in enumerate(zip(a,b)):
            p[i+j]+=x*u+y*v
    # GAP divides the scale (precision is at least 14 fractional bits).
    p[0]-=(unit//GAP)**2
    return primitive(p)


def positive(p):
    if not p or p[0]<=0 or sum(p)<=0: return False
    return len(p)==1 or index(p,[j*p[j] for j in range(1,len(p))])==0


def rectangle(poly,left,right,low=0,high=4):
    vertices=[(left,low),(right,low),(right,high),(left,high)]
    edges=[restrict(poly,z,v) for z,v in zip(vertices,vertices[1:]+vertices[:1])]
    slope=next(k for k in range(5) if all(b[0]+k*a[0] for a,b,_ in edges))
    winding2=0
    for a,b,unit in edges:
        p=modulus_polynomial(a,b,unit)
        if not positive(p):raise ValueError(('gap',left,right,low,high))
        aa=[x-slope*y for x,y in zip(a,b)];bb=[y+slope*x for x,y in zip(a,b)]
        winding2+=index(bb,aa)
    assert winding2%2==0 and winding2>=0
    return winding2//2


def main():
    if not __debug__:raise SystemExit('rerun without -O')
    quick='--quick' in sys.argv
    # Repeated roots, nontransverse ray crossings, and an even contact with 0.
    assert index([-1,2],[1])==1 and index([-1,2],[-1])==-1
    assert positive([2,-4,4]) and not positive([1,-4,4])
    assert rectangle([(-1<<BITS,0),(0,0),(1<<BITS,0)],-8,8,-4,4)==2
    heights=[0,14,31] if quick else list(range(32))
    summary=Counter(); bydegree=Counter()
    for q in ([1] if quick else [1,3,4,5,8]):
        for ci,chi in enumerate(source.characters(q)):
            row=[]
            for j in heights:
                poly=reduce_model(source.model(q,chi,j));bydegree[len(poly)-1]+=1
                try:
                    count=rectangle(poly,-3,-1)
                    assert rectangle(poly,-1,4)==0
                    summary['cells']+=2
                    if count>1:
                        small=[rectangle(poly,-3,-1,0,2),rectangle(poly,-3,-1,2,4)]
                        assert max(small)<=1 and sum(small)==count
                        summary['subcells']+=2
                    if count:row.append((j,count))
                    summary['zeros']+=count
                except Exception as e:
                    raise RuntimeError((q,ci,j)) from e
            print(f'q={q}, phases={tuple(chi[a] for a in sorted(chi))}, positive cells={row}',flush=True)
    print('Tallies',dict(summary),'degree histogram',dict(sorted(bydegree.items())),flush=True)

if __name__=='__main__':main()
