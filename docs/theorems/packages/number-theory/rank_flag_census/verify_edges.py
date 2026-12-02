#!/usr/bin/env python3
"""Independent brute-force check of adjacent weight-pair filters."""
from census import *
from verify import flats,brute
from functools import lru_cache
F=Form(5,0b10001,[(0,1),(2,3)],[1,2,4,3,5]);f=(0,0,0,0,0,0,0,1)
for affine in (False,True):
    lev=flats(5,affine); h=brute(F,f,lev)
    for slack in (0,1,3):
        allowed_pairs={k:{(x,y) for x in h[k] for y in h[k-1] if x-y<=(1<<max(0,k-2))+slack} for k in range(1,6)}
        @lru_cache(None)
        def direct(k,U):
            if k==0:return 1
            x=sum(F.value(v,f) for v in U)
            return sum(direct(k-1,W) for W in lev[k-1] if W<=U and (x,sum(F.value(v,f) for v in W)) in allowed_pairs[k])
        a=constrained_flags(F,f,{},affine,allowed_pairs);b=direct(5,frozenset(range(32)));assert a==b
        print('affine',affine,'slack',slack,'count',a,'PASS')
