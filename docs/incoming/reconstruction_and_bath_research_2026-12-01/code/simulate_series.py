#!/usr/bin/env python3
"""Optional Monte Carlo diagnostic of the random-series scaling.

This simulates the proven surrogate exponential series, not the exact
four-state posterior. The finite horizon and sampling error are explicit.
No numerical value here is used to establish a theorem.
"""
import argparse
import csv
import json
from pathlib import Path
import numpy as np
from scipy.stats import gamma, kstest

p=argparse.ArgumentParser()
p.add_argument('--samples',type=int,default=3000)
p.add_argument('--horizon',type=float,default=30.0)
p.add_argument('--seed',type=int,default=20261201)
args=p.parse_args()
root=Path(__file__).resolve().parents[1]
(root/'verification').mkdir(exist_ok=True)
rng=np.random.default_rng(args.seed)
alpha=1.5; sigma=1.0
rows=[]
for law in ('sign','uniform'):
    for eps in (.2,.1,.05):
        n=int(np.ceil(args.horizon/(eps*eps)))
        S=np.zeros(args.samples); acc=np.zeros(args.samples)
        for begin in range(0,n,128):
            count=min(128,n-begin)
            if law=='sign':
                xi=2*rng.integers(0,2,size=(count,args.samples))-1
            else:
                xi=rng.uniform(-np.sqrt(3),np.sqrt(3),size=(count,args.samples))
            sums=S+np.cumsum(alpha*eps*eps+sigma*eps*xi,axis=0)
            acc+=np.exp(-2*sums).sum(axis=0)
            S=sums[-1]
        J=eps*eps*acc
        G=1/(2*sigma*sigma*J)
        rows.append({'increment_law':law,'epsilon':eps,'samples':args.samples,'scaled_horizon':args.horizon,
                     'mean_gamma_surrogate':float(G.mean()),'target_mean':alpha/(sigma*sigma),
                     'median_gamma_surrogate':float(np.median(G)),
                     'target_median':float(gamma.ppf(.5,alpha/(sigma*sigma))),
                     'KS_distance':float(kstest(G,'gamma',args=(alpha/(sigma*sigma),)).statistic)})
        print(json.dumps(rows[-1]),flush=True)
result={'scope':'Finite-horizon Monte Carlo of the exponential series, not exact posterior simulation.',
        'seed':args.seed,'rows':rows}
(root/'verification/series_simulation.json').write_text(json.dumps(result,indent=2)+'\n')
with (root/'tables/series_simulation.csv').open('w',newline='') as f:
    w=csv.DictWriter(f,fieldnames=rows[0].keys());w.writeheader();w.writerows(rows)
