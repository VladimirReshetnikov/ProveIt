"""Numerically check the closed-form exponent profiles in paper.tex.
The analytic arguments, not these finite checks, establish the theorems.
Uses only the Python standard library.
"""
import csv
import math
from pathlib import Path

def R(b,h):
    return 2*b if h <= b/2 else b+h+b*b/(4*h)

def P(b,t):
    return max(1+t,R(b,1-t),2*b)

def square(b,h):
    return h+1.25*b if h>=b else 2*b+h/4

def profile(r):
    b=(10*r-6+2*math.sqrt(9-4*r-r*r))/13 if r<=1.4 else (1+r)/3
    return b,r-b,1+r-b

def old(r):
    return 1+5*r/13 if r<=1 else (10+8*r)/13

def equal(x,y):
    assert abs(x-y)<1e-10,(x,y)

def main():
    t=(5-math.sqrt(7))/8
    p=(13-math.sqrt(7))/8
    equal(P(.5,t),p); equal(1+t,R(.5,1-t)); equal(32*t*t-40*t+9,0)
    equal(square(.5,11/16),21/16)
    b=math.sqrt(3)-1
    equal(P(b,.5),1.5); assert b+.5<2*b<1.5
    equal(square(11/16,.5),1.5)
    print(f'Balanced build: {p:.12f}; bulk per edit: {p-1:.12f}')
    print(f'Query-heavy beta: {b:.12f}; query exponent: {1-b:.12f}')
    print(f'Balanced dense-input volume exponent: {1.5-t:.12f}')
    for i in range(1,20000):
        r=i/10000
        b,t,d=profile(r)
        assert 0<b<1 and 0<=t<=1,(r,b,t)
        equal(max(P(b,t),r+1-b),d)
        if i!=10000: assert d<old(r),(r,d,old(r))
        else: equal(d,old(r))
        b0=8*r/13 if r<=1 else (3+5*r)/13
        t0=r-b0
        equal(max(1+t0,square(b0,1-t0),r+1-b0),old(r))
    for r in [0,1,1.4,2]:
        b,t,d=profile(r); equal(d,1+r-b)
    out=Path(__file__).with_name('exponents.csv')
    with out.open('w',newline='') as f:
        w=csv.writer(f); w.writerow(['query_count_exponent','beta','tau','square_bound','rectangular_bound','exponent_saving'])
        for r in [0,.25,.5,.75,1,1.25,1.4,1.5,1.75,2]:
            b,t,d=profile(r)
            w.writerow([f'{r:.2f}',f'{b:.12f}',f'{t:.12f}',f'{old(r):.12f}',f'{d:.12f}',f'{max(0,old(r)-d):.12f}'])
    print('19,999 interior grid points checked; all stated equality/strictness conditions passed.')
    print('ALL EXPONENT CHECKS PASSED')
if __name__=='__main__': main()
