#!/usr/bin/env python3
"""Exact rational witnesses for three already-recorded source corrections.
This verifies the small witnesses, not the full mathematical source packets.
"""
from fractions import Fraction as F
from pathlib import Path
import json
import sys

out = Path(sys.argv[1]) if len(sys.argv)>1 else Path('correction_checks.json')
# The documented Barnes cutoff: ceil(2^(0+5)*1^3/3)=11.
N = (32+2)//3
old = F(2,3*N)
assert N==11 and old>F(1,32) and old<=F(1,16)
newN = (64+2)//3
assert F(2,3*newN)<=F(1,32)
# Nested rational balls centered at 0: radii 2^(-k-2).
# The set {0,1/8} meets all balls, but 1/8 is not in all balls.
candidate=F(1,8)
radii=[F(1,2**(k+2)) for k in range(12)]
assert candidate<=radii[0] and candidate>radii[2]
assert all(radii[k+1]<radii[k] for k in range(11))
# Separated roots (0,+1), (0,-1), with arbitrarily fine rational
# boxes whose real-coordinate centers can be ordered either way.
fib=[]
for k in range(2,14):
    e=F(1,2**k)
    left=(-3*e/4,e/4)
    right=(-e/4,3*e/4)
    assert left[0]<=0<=left[1] and right[0]<=0<=right[1]
    assert sum(left)/2 < sum(right)/2
    assert -1+e < 1-e
    fib.append({'k':k,'width':str(e),'real_center_left':str(sum(left)/2),
                'real_center_right':str(sum(right)/2)})
result={'status':'passed','scope':'Exact witnesses only; these corrections were already documented by the repository.',
        'barnes':{'old_cutoff':N,'old_bound':str(old),'claimed':str(F(1,32)),
                  'corrected_cutoff':newN,'corrected_bound':str(F(2,3*newN))},
        'nested_name':{'candidate':str(candidate),'initial_radius':str(radii[0]),
                       'radius_at_k2':str(radii[2]),'extra_requirement':'Membership in every isolating region.'},
        'fiber':{'root_gap':'2','description':'Assign the two admissible real intervals to the two roots in either order. Both assignments enclose the same roots and reverse real-coordinate lexicographic order.',
                 'finite_samples':fib,'general_argument':'The same interval identities hold for every positive rational e<1.'}}
out.parent.mkdir(parents=True,exist_ok=True)
out.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
