#!/usr/bin/env python3
"""Finite exact tests for the paper, not a proof checker or a PDE solver.
Uses only Python's standard library. Tests a toy total machine with acceptance
and both head directions. The theorem uses an arbitrary fixed universal TM.
"""
from fractions import Fraction as F
from itertools import product

Q = ('start', 'scan', 'back', 'P')
G = ('_', '0', '1')
# Read a finite string. Accept on 1; without 1 the scan walks right forever.
# Use a left move before accepting to exercise the left-move affine branch.
T = {(q,a): ('scan',a,0) if q=='start' else
     ('back',a,-1) if q=='scan' and a=='1' else
     ('scan',a,1) if q=='scan' else
     ('P',a,0) if q=='back' else ('P',a,0)
     for q,a in product(Q,G)}
BOT, E = 'bot', 'E'
L = (BOT,E,*T.keys())
S = list(product(G,(0,1),L))
BLANK=('_',0,BOT)
DIGIT={a:2*i+1 for i,a in enumerate(S)}
B=2*len(S)+2

def R(q): return ('R',q)
def A(t): return ('A',t)
def Fs(t): return ('F',t)
def C(q): return ('C',q)
def Ls(q): return ('L',q)

def flag(i):
    kind,x=i
    return int((T[x][0] if kind in ('A','F') else x)=='P')

states=[(kind,q) for kind in ('R','C','L') for q in Q]+[(kind,t) for kind in ('A','F') for t in T]

def rule(i,sym):
    kind,x=i; a,m,l=sym
    if kind=='R' and m==0 and l!=E:
        tag=x,a; q,b,d=T[tag]; return A(tag),(b,0,l),d
    if kind=='A' and m==0 and l!=E: return Fs(x),(a,1,l),1
    if kind=='F' and m==0:
        if l==E: return C(T[x][0]),(a,0,x),1
        return Fs(x),(a,0,l),1
    if kind=='C' and m==0 and l==BOT: return Ls(x),(a,0,E),-1
    if kind=='L' and l!=E:
        if m==0: return Ls(x),(a,0,l),-1
        return R(x),(a,0,l),0
    return None

rules={(i,s): rule(i,s) for i,s in product(states,S) if rule(i,s) is not None}
seen={}; moves={}
for (i,a),(j,b,d) in rules.items():
    assert (j,b) not in seen
    seen[j,b]=i,a
    assert moves.setdefault(j,d)==d
    assert flag(i)<=flag(j)
print(f'Expanded rules: {len(rules)}; local injectivity and flag monotonicity verified.')

def interval(a): return F(DIGIT[a],B),F(DIGIT[a]+1,B)
def affine(x,y,a,b,d,e=None):
    ca,cb=DIGIT[a],DIGIT[b]
    if d==1: return (F(cb)+x)/B,B*y-ca
    if d==0: return x,y+F(cb-ca,B)
    ce=DIGIT[e]; return B*x-ce,F(ce,B)+(cb+B*y-ca)/B**2

def pair_interval(a,b):
    lo,hi=interval(b); return (DIGIT[a]+lo)/B,(DIGIT[a]+hi)/B

# Check exact corner-to-corner branch images.  Distinct image rectangles within
# a destination follow from (destination,written symbol) uniqueness and the
# pair-interval gap; verify that gap directly over all symbol intervals.
N=0
for (i,a),(j,b,d) in rules.items():
    for e in S if d==-1 else (None,):
        X=interval(e) if d==-1 else (F(0),F(1)); Y=interval(a)
        vals=[affine(x,y,a,b,d,e) for x,y in product(X,Y)]
        imx=(min(v[0] for v in vals),max(v[0] for v in vals)); imy=(min(v[1] for v in vals),max(v[1] for v in vals))
        expected=(interval(b),(F(0),F(1))) if d==1 else ((F(0),F(1)),interval(b)) if d==0 else ((F(0),F(1)),pair_interval(e,b))
        assert (imx,imy)==expected
        N+=1
print(f'Exact affine rectangle images checked: {N}.')

def digit_code(tape,head,side):
    # head-relative code, followed by exact constant-blank geometric tail
    if side=='right': n=max(0,max(tape.keys(),default=head-1)-head+1); inds=[head+i for i in range(n)]
    else: n=max(0,head-min(tape.keys(),default=head)); inds=[head-i-1 for i in range(n)]
    return sum((F(DIGIT[tape.get(k,BLANK)], B**(r+1)) for r,k in enumerate(inds)),F(0))+F(DIGIT[BLANK],(B-1)*B**n)

def run(word,steps):
    tape={k:(a,0,BOT) for k,a in enumerate(word)}
    tape[2]=(tape.get(2,BLANK)[0],0,E)
    i=R('start'); head=0; first=None; ready=0; old_flag=0
    for n in range(steps):
        if i[0]=='R':
            assert all(s[1]==0 for s in tape.values())
            assert tape.get(ready+2,BLANK)[2]==E
            assert all(tape.get(k,BLANK)[2] in T for k in range(2,ready+2))
            assert abs(head)<=ready
            ready+=1
        assert old_flag<=flag(i); old_flag=flag(i)
        if old_flag and first is None: first=n
        a=tape.get(head,BLANK); e=tape.get(head-1,BLANK)
        x,y=digit_code(tape,head,'left'),digit_code(tape,head,'right')
        j,b,d=rules[i,a]
        predicted=affine(x,y,a,b,d,e)
        tape[head]=b; head+=d; i=j
        actual=digit_code(tape,head,'left'),digit_code(tape,head,'right')
        assert actual==predicted
    return first,ready

for word in ('','0','001','1'):
    first,ready=run(word,180)
    assert (first is not None)==('1' in word)
    print(f'word={word!r}: first marked step={first}, ready checkpoints={ready}; exact radix transitions checked.')

# Verify separated base-4 decoding for all 8-bit patterns, allowing worst-case
# suffix contribution, and the paper's strict approximation error margin.
for bits in product((0,1), repeat=8):
    base=sum((F(3,4**(i+1))*b for i,b in enumerate(bits)),F(0))
    for tail in (F(0),F(1,4**8)):
        r=base+tail
        for e,bit in enumerate(bits):
            u=F(1,4**(e+1)); eps=u/3
            assert ((r-eps)>2*u)==bool(bit)
            assert ((r+eps)>2*u)==bool(bit)
            r-=3*u*bit
print('All 256 eight-bit patterns: separated decoding verified at both extreme tails and perturbed observations.')
print('PASS. These finite checks are illustrative; the theorem is proved in the manuscript.')
