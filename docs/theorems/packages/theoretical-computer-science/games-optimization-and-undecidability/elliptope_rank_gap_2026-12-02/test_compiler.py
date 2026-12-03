#!/usr/bin/env python3
"""Deterministic exact identity tests, including nonzero residuals."""
from compiler import Circuit, equations, laurent, verify_export
from fractions import Fraction as F
from collections import Counter
from pathlib import Path
import random, json

def multiply(u,v):
    a,b=u;c,d=v;return a*c-b*d,a*d+b*c

def power(u,k):
    if k<0:u=(u[0],-u[1]);k=-k
    v=(F(1),F(0))
    for _ in range(k):v=multiply(v,u)
    return v

def check_identity(eq, values):
    ids,p=laurent(eq)
    circ={j:((16-values[j]**2)/(16+values[j]**2),8*values[j]/(16+values[j]**2)) for j in ids}
    sums=[F(0),F(0)]
    for k,c in p.items():
        v=(F(c[0]),F(c[1]))
        for j,a in zip(ids,k):v=multiply(v,power(circ[j],a))
        for i in range(2):sums[i]+=v[i]
    poly=F(0)
    for c,term in eq:
        w=F(c)
        for j in term:w*=values[j]
        poly+=w
    for j in ids:
        m=max(Counter(term)[j] for _,term in eq)
        poly*=(2*(1+circ[j][0]))**m
    assert sums==[poly,0]

if __name__=='__main__':
    rng=random.Random(20261202);count=0
    for expr in ['1','x*x-9','x**4+3*x*y-7','-(x-y)*(x+y)+12']:
        c=Circuit();out=c.compile(expr)
        for _ in range(8):
            v={j:F(rng.randint(-9,9),rng.randint(3,11)) for j in range(len(c.ops)+2)}
            for eq in equations(c,out):check_identity(eq,v);count+=1
    print('Exact Laurent identity tests passed:',count)
    for name in ['no_root.json','has_root.json']:
        obj=json.loads(Path(name).read_text());verify_export(obj)
        print(name,'verified:',obj['matrix_order'],'nodes,',len(obj['constraints']),'constraints; all three trace-interior checks passed')
