#!/usr/bin/env python3
"""Compile integer equality systems to exact symbolic Ramsey configurations."""
import argparse
import json
import sympy as S
from verify import compile_system, anchors, sparse_average, D4


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('file', help='JSON matrix or JSON object with a selected matrix')
    p.add_argument('--key', help='select a matrix from a JSON object')
    p.add_argument('--expand', action='store_true', help='include all indexed sparse orbit points as group codes')
    p.add_argument('--columns',type=int,help='number of columns if there are no rows')
    args=p.parse_args()
    data=json.load(open(args.file))
    if args.key: data=data[args.key]
    if not isinstance(data,list) or any(not isinstance(r,list) for r in data): p.error('expected a list of integer rows')
    if not data:
        if not args.columns or args.columns<1: p.error('empty matrix requires --columns')
        A=S.zeros(0,args.columns)
    else:
        k=len(data[0])
        if k<1 or any(len(r)!=k or any(type(a)!=int for a in r) for r in data): p.error('expected nonempty equal-length rows of integers')
        A=S.Matrix(data)
    rows,J=compile_system(A)
    b=len(rows[0]); h=b.bit_length()
    out={
        'parameter':'any transcendental real t',
        'v0':['3/5','4/5'],
        'v1':['(3*(1-t*t)-8*t)/(5*(1+t*t))','(6*t+4*(1-t*t))/(5*(1+t*t))'],
        'group_codes': [{'permutation':list(g[0]),'signs':list(g[1])} for g in D4],
        'planes':b, 'ambient_dimension':2*b, 'seed_rows':rows,
        'weight_embedding': [[int(a) for a in r] for r in J.tolist()],
        'base_retention':'all tuples of D4 group codes with at most two nonidentity positions (identity code 0)',
        'other_retention':f'for each a in [0,{(1<<h)-1}] and common D4 element H, use g_j=(-1)^popcount(a & (j+1)) H for j=0,...,{b-1}',
        'indexed_point_bound':1+7*b+49*b*(b-1)//2+8*(1<<h)*(len(rows)-1),
        'hypothesis':'the input system has a strictly positive solution; not checked by this compiler'}
    if args.expand:
        out['base_group_tuples']=[[D4.index(g) for g in gs] for gs in anchors(b)]
        out['other_seed_group_tuples']=[[D4.index(g) for g in gs] for gs in sparse_average(b)]
    print(json.dumps(out,indent=2))

if __name__=='__main__': main()
