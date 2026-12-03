#!/usr/bin/env python3
"""Compute the two structural lists without enumerating paths.
Input JSON: {"weights":[...], "edges":[[u,v],...]}, vertices 0..n-1.
Parallel edges allowed; no directed cycles. Numeric rho uses the stipulated formula.
"""
import json, math, sys
from collections import defaultdict, deque


def rectangles(m):
    """(depth, left interval, right interval); half-open endpoints."""
    ans = []
    def visit(lo, hi, depth):
        if hi-lo == 1:
            ans.append((depth, (lo, hi), (lo, hi)))
        else:
            mid = (lo+hi)//2
            ans.append((depth, (lo, mid), (mid, hi)))
            visit(lo, mid, depth+1)
            visit(mid, hi, depth+1)
    visit(0,m,0)
    return ans


def structure(weights, edges):
    n = len(weights)
    assert n and all(type(x) is int and x>0 for x in weights)
    incoming=[[] for _ in weights]; outgoing=[[] for _ in weights]
    for e,(u,v) in enumerate(edges):
        assert 0<=u<n and 0<=v<n
        incoming[v].append((u,e)); outgoing[u].append((v,e))
    indeg=list(map(len,incoming)); queue=deque(v for v in range(n) if not indeg[v]); order=[]
    while queue:
        u=queue.popleft(); order.append(u)
        for v,_ in outgoing[u]:
            indeg[v]-=1
            if not indeg[v]: queue.append(v)
    if len(order)!=n: raise ValueError('not a DAG')
    P=list(weights); S=list(weights)
    for v in order:
        for u,_ in incoming[v]: P[v]+=P[u]
    for u in reversed(order):
        for v,_ in outgoing[u]: S[u]+=S[v]
    D=sum(d*p for d,p in zip(weights,P)); assert D==sum(d*s for d,s in zip(weights,S))
    potential=[p.bit_length()-s.bit_length() for p,s in zip(P,S)]
    pred={}; succ={}; heavy=set()
    for e,(u,v) in enumerate(edges):
        if 2*P[u]>P[v] and 2*S[v]>S[u]:
            assert u not in succ and v not in pred
            succ[u]=(v,e); pred[v]=(u,e); heavy.add(e)
    chains=[]
    for v in order:
        if v not in pred:
            vs=[v]; es=[]
            while vs[-1] in succ:
                u,e=succ[vs[-1]]; vs.append(u); es.append(e)
            chains.append((vs,es))
    heights=list(weights)
    for v in order:
        for u,_ in incoming[v]: heights[v]=max(heights[v],heights[u]+weights[v])
    blocks=[]; split=[]
    for chain_id,(vs,_) in enumerate(chains):
        m=len(vs); rr=rectangles(m)
        left=[[] for _ in vs]; right=[[] for _ in vs]
        for k,(_,I,J) in enumerate(rr):
            for i in range(*I): left[i].append(k)
            for j in range(*J): right[j].append(k)
        middles=defaultdict(list)
        for j in range(m):
            for b1 in right[j]:
                for b2 in left[j]: middles[b1,b2].append(j)
        e=[P[v]-(P[vs[i-1]] if i else 0) for i,v in enumerate(vs)]
        f=[S[v]-(S[vs[i+1]] if i+1<m else 0) for i,v in enumerate(vs)]
        ep=[0]; fp=[0]
        for a,b in zip(e,f): ep.append(ep[-1]+a); fp.append(fp[-1]+b)
        for (b1,b2),J in sorted(middles.items()):
            u,I,_=rr[b1]; w,_,K=rr[b2]
            r=ep[I[1]]-ep[I[0]]; c=fp[K[1]]-fp[K[0]]
            shape=(r,sum(weights[vs[j]] for j in J),c)
            record={'id':(chain_id,b1,b2),'I':I,'J':J,'K':K,'shape':shape,'depths':(u,w)}
            blocks.append(record)
            parts=defaultdict(list)
            for j in J: parts[potential[vs[j]]].append(j)
            for h,jj in sorted(parts.items()):
                split.append(dict(record,J=jj,shape=(r,sum(weights[vs[j]] for j in jj),c),color=(h,u,w)))
    return {'D':D,'H':max(heights),'P':P,'S':S,'potential':potential,'heavy':heavy,'chains':chains,'blocks':blocks,'split':split}


def log_rho(shape):
    x,y,z=sorted((math.log2(i) for i in shape),reverse=True)
    return x+y+(max(0.,(x+y)*z-x*y)**2/(4*x*y*z) if z else 0.)


def logsum(vals):
    vals=list(vals); largest=max(vals)
    return largest+math.log2(sum(2**(v-largest) for v in vals))


def summary(weights,edges):
    st=structure(weights,edges)
    phi=logsum(log_rho(b['shape']) for b in st['blocks'])
    return {'D':st['D'],'H':st['H'],'original_blocks':len(st['blocks']),
            'split_blocks':len(st['split']),'colors':len({b['color'] for b in st['split']}),
            'log2_Phi_approx':phi,'log_D_Phi_approx':phi/math.log2(st['D']) if st['D']>1 else None,
            'shapes':[b['shape'] for b in st['blocks']],
            'colored_shapes':[{'shape':b['shape'],'color':b['color']} for b in st['split']]}

if __name__=='__main__':
    if len(sys.argv)!=2: sys.exit('usage: python3 predict.py input.json')
    with open(sys.argv[1]) as f: data=json.load(f)
    print(json.dumps(summary(data['weights'],data['edges']),indent=2))
