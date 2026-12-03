#!/usr/bin/env python3
"""Deterministic relative approximation of the variance excess and log variance.

Input is a JSON object with n, root, edges ([u,v,weight]), p, delta, epsilon.
Use rational strings for exact input. The spectral margin ||I-Q||_2 <= delta
is certified by a maximum row-sum check, or may be supplied as a promise.
"""
import argparse
from fractions import Fraction as F
import json


def approximate(data, trust_bound=False):
    n=int(data['n']);root=int(data['root']);p=F(data['p']);d=F(data['delta']);eps=F(data['epsilon'])
    if n<1 or not 0<=root<n or not (0<p<1 and 0<d<1 and 0<eps<1):
        raise ValueError('Invalid n, root, p, delta, or epsilon')
    G=[{} for _ in range(n)]
    for i,j,a in data['edges']:
        a=F(a)
        if not (0<=i<n and 0<=j<n and i!=j and a>0 and j not in G[i]):
            raise ValueError('Invalid or repeated undirected edge')
        G[i][j]=a;G[j][i]=a
    if max(map(len,G))>3:raise ValueError('Maximum degree must be at most three')
    rowbound=max(sum(row.values(),F(0)) for row in G)
    if rowbound>d and not trust_bound:
        raise ValueError('Row-sum certificate failed. Use --trust-bound only if the spectral norm bound is known separately.')
    ell=2;bound=d/(1-d)
    while bound>eps:
        ell+=1;bound*=d
    B2=p*sum((a*a for a in G[root].values()),F(0))
    if B2==0:
        return {'variance':'1','variance_excess':'0','log_variance':'0','truncation_length':ell,'absolute_tail_bound':'0'}
    pp=[p**j for j in range(ell+1)]
    V=F(0);L=F(0);seen={root:1}
    def dfs(v,j,a,r,m):
        nonlocal V,L
        if j and v==root:
            w=a*pp[r];V+=w;L+=w/m
        if j==ell:return
        for w,weight in G[v].items():
            isnew=w not in seen
            seen[w]=seen.get(w,0)+1
            dfs(w,j+1,a*weight,r+isnew,m+(v==root))
            seen[w]-=1
            if seen[w]==0:del seen[w]
    dfs(root,0,F(1),0,0)
    return {'variance':str(1+V),'variance_excess':str(V),'log_variance':str(L),
            'variance_decimal':float(1+V),'variance_excess_decimal':float(V),'log_variance_decimal':float(L),
            'truncation_length':ell,'relative_tail_bound':str(bound),'absolute_tail_bound':str(B2*bound),
            'row_sum_certificate':rowbound<=d,'spectral_margin_used':str(d)}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input');parser.add_argument('--trust-bound',action='store_true')
    a=parser.parse_args()
    with open(a.input) as f:data=json.load(f)
    print(json.dumps(approximate(data,a.trust_bound),indent=2))
