#!/usr/bin/env python3
"""Finite exact regression tests, not a proof assistant or H10 solver."""
import json, math
from fractions import Fraction
from pathlib import Path
from compiler import *
HERE=Path(__file__).resolve().parent
examples=[('compact_yes',{'n':1,'terms':[[1,[2]],[-1,[0]]]},'compact'),
          ('compact_no',{'n':1,'terms':[[1,[2]],[-2,[0]]]},'compact'),
          ('marked_yes',{'n':1,'terms':[[1,[1]],[-1,[0]]]},'marked'),
          ('marked_no',{'n':1,'terms':[[2,[1]],[-1,[0]]]},'marked')]
for name,poly,mode in examples:
    obj,(C,out,labels,rows,sat)=compile_group(poly,mode)
    N=len(labels); print(f'{name}: N={N}, block generators={2*N}, central rank={obj["central_rank"]}, relation rank={len(sat)}',flush=True)
    if mode=='compact':
        v,e,M=fixed_rank2(labels); check(M,sat)
        a=labels.index('a'); assert M[0][0]==1 and M[a][a]==2 and M[0][a]==0
        assert M[0][0]*M[a][a]-M[0][a]**2==2
        print('  verified rank-two integral cross-commutator witness with pivot 1')
        if name.endswith('yes'):
            w=rational_lift(C,out,labels,[1]); check(outer(w),sat)
            D=math.lcm(*(x.denominator for x in w)); c=[int(D*x) for x in w]
            assert math.gcd(*c)==1; check(outer(c),sat)
            print(f'  rational rank-one witness and primitive integer vector (denominator {D})')
    else:
        w=[1]+C.eval([Fraction(0),Fraction(1,2)]); check(outer(w),sat)
        print('  exact normalized rational retraction witness')
        if name.endswith('yes'):
            w=[1]+C.eval([1,0]); check(outer(w),sat)
            print('  exact normalized integral retraction witness')
    d=math.lcm(*obj['smith_invariants']) if obj['smith_invariants'] else 1
    for p in [2,3,5,7,11,23,29,101]:
        a=0; b=d
        while b%p==0: a+=1; b//=p
        for k in [1,2,3]:
            w=local_lift(C,out,labels,mode,p,k+a); check(outer(w),rows,p**(k+a)); check(outer(w),sat,p**k)
            assert w[0]==1
    print('  verified normalized rank-one witnesses modulo p, p^2, p^3 for 8 primes')
    if name in ['compact_no','marked_no']:
        (HERE/(name+'_input.json')).write_text(json.dumps(poly,indent=2)+'\n')
        (HERE/(name+'_group.json')).write_text(json.dumps(obj,separators=(',',':'))+'\n')
print('All exact checks passed. The no cases are proved in the paper, not by search.')
