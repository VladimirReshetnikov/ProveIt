#!/usr/bin/env python3
"""Optional exploratory floating-point LP. Writes candidate.json, not certificate.json.
Solver output is not trusted: use verify_certificate.verify on the candidate.
Requires NumPy and SciPy. Exact certificate verification uses only stdlib.
"""
import numpy as np
from fractions import Fraction as F
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import sys, math,time
from pathlib import Path
# density in frequency coordinate, base y in [1,5] bins step 1/D
D=int(sys.argv[1]) if len(sys.argv)>1 else 120
Y=int(sys.argv[2]) if len(sys.argv)>2 else 64
floor=float(sys.argv[3]) if len(sys.argv)>3 else .2
ratios=[F(x) for x in "5/4,11/8,3/2,13/8,7/4,15/8,2,17/8,9/4,19/8,5/2,21/8,11/4,23/8,47/16".split(",")]
if len(sys.argv)>4: ratios=[F(x) for x in sys.argv[4].split(',')]
types=[(F(1,2),[F(h) for h in range(1,Y+1,2)],'odd')]
for r in ratios:
    z=[]; k=0
    while 1+k*(1+r)<Y:
        z.extend([v+k*(1+r) for v in (1,r) if v+k*(1+r)<=Y]); k+=1
    types.append((2/(1+r),z,str(r)))
# variables all types in [1,5], but three types only base <3 (optimization)
bounds=[]; c=[]; events={}; specs=[]
for ti,(coef,zs,name) in enumerate(types):
    for j in range(D,(5 if ti==0 else 3)*D):
        a,b=F(j,D),F(j+1,D); k=len(c); specs.append((ti,a,b)); c.append(float(coef)*math.log(float(b/a)))
        bounds.append((floor if ti==0 and j<3*D else 0,None))
        for z in zs:
            l,r=a*z,min(b*z,F(Y))
            if l>=r: continue
            events.setdefault(l,[]).append((k,float(1/z)))
            events.setdefault(r,[]).append((k,-float(1/z)))
keys=sorted(events);active={}; rr=[];cc=[];vv=[];dem=[]
for i,x in enumerate(keys[:-1]):
    for k,w in events[x]:
        v=active.get(k,0)+w
        if abs(v)<1e-10: active.pop(k,None)
        else: active[k]=v
    for k,v in active.items():rr.append(i);cc.append(k);vv.append(-v)
    dem.append(-1/(2*math.sqrt(float(x))))
A=coo_matrix((vv,(rr,cc)),shape=(len(dem),len(c))).tocsr()
print('size',A.shape,A.nnz,flush=True)
t=time.time();res=linprog(c,A_ub=A,b_ub=dem,bounds=bounds,method='highs');print(res.message,res.fun,time.time()-t,flush=True)
if res.success:
    import json
    rows=[]
    for (ti,a,b),v in zip(specs,res.x):
        if v>1e-8: rows.append([types[ti][2],str(a),str(b),math.ceil((v+1e-10)*10**8)])
    print('nonzero',len(rows),'pair cost',sum(c[k]*res.x[k] for k,(ti,a,b) in enumerate(specs) if ti),flush=True)
    json.dump({'cutoff':Y,'denominator':10**8,'rows':rows},open(Path(__file__).with_name('candidate.json'),'w'))
