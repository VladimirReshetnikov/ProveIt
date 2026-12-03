#!/usr/bin/env python3
"""Polynomial-size certificate for the instance profile, no path enumeration.
Input JSON: {"weights": [positive ints], "edges": [[u,v], ...]}.
Vertex labels are 0..n-1, parallel edges are retained; any acyclic order is allowed.
The integer estimate E obeys E <= P <= 16 E under the rectangular premise.
"""
from collections import deque
from fractions import Fraction
import argparse, json


def omega(x,y,z):
    x,y,z=sorted((x,y,z),reverse=True)
    if not z: return Fraction(x+y)
    return Fraction(x+y)+Fraction(max(0,(x+y)*z-x*y)**2,4*x*y*z)


def shapes(weights,edges):
    n=len(weights)
    if not n or any(type(w)!=int or w<=0 for w in weights): raise ValueError('positive integer weights required')
    out=[[] for _ in weights]; incoming=[[] for _ in weights]
    for e,(u,v) in enumerate(edges):
        if not (0<=u<n and 0<=v<n): raise ValueError('invalid vertex')
        out[u].append(e); incoming[v].append(e)
    indeg=[len(a) for a in incoming]; q=deque(v for v in range(n) if not indeg[v]); order=[]
    while q:
        u=q.popleft(); order.append(u)
        for e in out[u]:
            v=edges[e][1]; indeg[v]-=1
            if not indeg[v]: q.append(v)
    if len(order)!=n: raise ValueError('quiver must be acyclic')
    P=weights[:]; S=weights[:]; span=weights[:]
    for u in order:
        for e in out[u]:
            v=edges[e][1]; P[v]+=P[u]; span[v]=max(span[v],span[u]+weights[v])
    for u in reversed(order):
        for e in out[u]: S[u]+=S[edges[e][1]]
    D=sum(w*p for w,p in zip(weights,P)); H=max(span)
    heavy={e for e,(u,v) in enumerate(edges) if 2*P[u]>P[v] and 2*S[v]>S[u]}
    nxt={edges[e][0]:edges[e][1] for e in heavy}; pred={edges[e][1] for e in heavy}
    # Weighted counts of entry and exit paths, from the same P,S recurrences.
    E=[weights[v]+sum(P[edges[e][0]] for e in incoming[v] if e not in heavy) for v in range(n)]
    F=[weights[v]+sum(S[edges[e][1]] for e in out[v] if e not in heavy) for v in range(n)]
    def prefix(vals):
        p=[0]
        for v in vals: p.append(p[-1]+v)
        return p
    def rect(lo,hi):
        if hi-lo==1: return [(lo,hi,lo,hi)]
        mid=(lo+hi)//2
        return [(lo,mid,mid,hi)]+rect(lo,mid)+rect(mid,hi)
    blocks=[]
    for start in order:
        if start in pred: continue
        chain=[start]
        while chain[-1] in nxt: chain.append(nxt[chain[-1]])
        EP=prefix(E[v] for v in chain); WP=prefix(weights[v] for v in chain); FP=prefix(F[v] for v in chain)
        rs=rect(0,len(chain))
        for i0,i1,j0,j1 in rs:
            for k0,k1,l0,l1 in rs:
                a,b=max(j0,k0),min(j1,k1)
                if a<b: blocks.append((EP[i1]-EP[i0],WP[b]-WP[a],FP[l1]-FP[l0]))
    return D,H,blocks


def estimate(weights,edges,show_shapes=False):
    D,H,blocks=shapes(weights,edges)
    E=0
    for r,t,c in blocks:
        e=omega(*(d.bit_length()-1 for d in (r,t,c)))
        E+=1<<(e.numerator//e.denominator)
    ans={'D':D,'H':H,'blocks':len(blocks),'profile_lower':E,'profile_upper':16*E}
    if show_shapes: ans['shapes']=blocks
    return ans

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',help='JSON input quiver'); parser.add_argument('--shapes',action='store_true')
    args=parser.parse_args()
    with open(args.input) as f: data=json.load(f)
    print(json.dumps(estimate(data['weights'],data['edges'],args.shapes),indent=2))
