#!/usr/bin/env python3
"""Construct the permutation pair in Theorem 1.1 from a transitive action.
Input JSON: {"generators": [[...], ...]}, zero-based permutations, right actions.
Output: a,b and quotient map to the fixed regular Hurwitz dessin.
"""
from verify_certificate import A,B,LABEL,N,ROOT,cycles_of
from math import isqrt
from pathlib import Path
import json, argparse

def prime_after(n):
    while True:
        n+=1
        if n>=2 and all(n%j for j in range(2,isqrt(n)+1)):return n

def invperm(g):
    h=[0]*len(g)
    for i,j in enumerate(g):h[j]=i
    return h

def transitive(gens):
    seen={0};todo=[0]
    while todo:
        x=todo.pop()
        for g in gens:
            y=g[x]
            if y not in seen:seen.add(y);todo.append(y)
    return len(seen)==len(gens[0])

def compress(gens):
    assert gens and gens[0]; n=len(gens[0]);k=len(gens)
    assert all(sorted(g)==list(range(n)) for g in gens) and transitive(gens)
    r=prime_after(2*k);S=[2*r*i+(i*i%r) for i in range(2*k)]
    p=prime_after(2*S[-1]);assert p<64*k*k
    assert len({(a-b)%p for a in S for b in S if a!=b})==len(S)*(len(S)-1)
    identity=list(range(n));per_layer=[identity]*p
    for i,s in enumerate(S):per_layer[s]=gens[i//2]
    sigma=[((i+1)%p)*n+x for i in range(p) for x in range(n)]
    tau=[i*n+per_layer[i][x] for i in range(p) for x in range(n)]
    assert transitive([sigma,tau]);return sigma,tau,p

def lift(x,y):
    m=len(x);g={'':list(range(m)),'x':x,'X':invperm(x),'y':y,'Y':invperm(y)}
    aa=[A[q]*m+g[LABEL[q]][t] for q in range(N) for t in range(m)]
    bb=[B[q]*m+t for q in range(N) for t in range(m)]
    assert transitive([aa,bb])
    ab=[bb[t] for t in aa]
    assert all(len(c)==2 for c in cycles_of(aa))
    assert all(len(c)==3 for c in cycles_of(bb))
    assert all(len(c)==7 for c in cycles_of(ab))
    return aa,bb

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('input',nargs='?');p.add_argument('output',nargs='?');p.add_argument('--self-test',action='store_true');args=p.parse_args()
    if args.self_test:gens=[[1,0,3,2],[2,3,0,1]] # regular Klein four action
    else:
        if not args.input or not args.output:p.error('input and output required except for --self-test')
        gens=json.loads(Path(args.input).read_text())['generators']
    x,y,p0=compress(gens);aa,bb=lift(x,y);m=len(x)
    result={'a':aa,'b':bb,'quotient_layer':[i//m for i in range(len(aa))],
            'relative_degree':m,'cyclic_prime':p0,'genus':1+13*m}
    if args.output:Path(args.output).write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(json.dumps({'input_degree':len(gens[0]),'input_generators':len(gens),'cyclic_prime':p0,
                      'relative_degree':m,'degree':len(aa),'genus':1+13*m,
                      'uniform_cycle_lengths':[2,3,7],'transitivity_checked':True},indent=2))
if __name__=='__main__':main()
