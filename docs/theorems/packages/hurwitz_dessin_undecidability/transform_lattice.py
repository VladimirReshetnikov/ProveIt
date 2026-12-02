#!/usr/bin/env python3
"""Effective reduction L -> L^+ or L^+ ordinal sum Sub(PSL2(F13)).
Input: JSON {"order": [[0,1,...], ...]}, with order[i][j]=1 iff i<=j.
Output: exact order table and Hasse cover relations (zero-based indices).
"""
import argparse,json
from pathlib import Path
from itertools import product

def validate(o):
    n=len(o);assert n and all(len(r)==n and all(v in (0,1) for v in r) for r in o)
    assert all(o[i][i] for i in range(n))
    assert all(not(o[i][j] and o[j][i]) for i,j in product(range(n),repeat=2) if i!=j)
    assert all(not(o[i][j] and o[j][k]) or o[i][k] for i,j,k in product(range(n),repeat=3))
    for i,j in product(range(n),repeat=2):
        u=[k for k in range(n) if o[i][k] and o[j][k]]
        l=[k for k in range(n) if o[k][i] and o[k][j]]
        assert sum(all(o[k][h] for h in u) for k in u)==1
        assert sum(all(o[h][k] for h in l) for k in l)==1
    return next(i for i in range(n) if all(o[j][i] for j in range(n)))
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('input');p.add_argument('output');p.add_argument('--relative',action='store_true');p.add_argument('--covers-only',action='store_true');args=p.parse_args()
    o=json.loads(Path(args.input).read_text())['order'];top=validate(o);n=len(o)
    cov=[[i,j] for i,j in product(range(n),repeat=2) if i!=j and o[i][j] and not any(k not in (i,j) and o[i][k] and o[k][j] for k in range(n))]
    cov.append([top,n]);q={'subgroups':[[ROOT]],'covers':[]} if args.relative else json.loads(Path(__file__).with_name('fixed_subgroup_lattice.json').read_text())
    masks=[sum(1<<i for i in h) for h in q['subgroups']];s=len(masks)
    cov.extend([n+i,n+j] for i,j in q['covers'])
    result={'size':n+s,'original_size':n,'junction':n,'covers':cov}
    if not args.covers_only:
        result['order']=[list(r)+[1]*s for r in o]+[[0]*n+[int(a&b==a) for b in masks] for a in masks]
    Path(args.output).write_text(json.dumps(result,separators=(',',':'))+'\n')
from verify_certificate import ROOT
if __name__=='__main__':main()
