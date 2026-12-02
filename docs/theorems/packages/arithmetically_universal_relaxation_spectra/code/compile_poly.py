#!/usr/bin/env python3
"""Compile an integer polynomial in nonnegative variables to quadratic gate residuals."""
import json,sys
from verify import compile_poly
if len(sys.argv)!=3:
    raise SystemExit('usage: python3 code/compile_poly.py INPUT.json OUTPUT.json')
with open(sys.argv[1]) as f:
    obj=json.load(f)
c=compile_poly(obj['input_count'],obj['terms'])
with open(sys.argv[2],'w') as f:
    json.dump(c.description(),f,indent=2);f.write('\n')
