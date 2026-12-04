"""Exact exponent profiles for ForkFlow (rational beta and gamma)."""
from fractions import Fraction as F
from math import sqrt,log2

def rect(beta):
    assert 0 < beta <= 1
    return F(2) if beta <= F(1,2) else 1+beta+1/(4*beta)

def profile(beta):
    return rect(beta)-beta, 2*beta, 2-beta, 1+beta

def block(beta,gamma):
    assert 0 < beta <= 1 and 0 < gamma <= 1
    return 2*beta+gamma/4 if gamma<=beta else gamma*rect(beta/gamma)

for b in map(F,['1/2','2/3','3/4','4/5','9/10']):
    print(f'beta={b}: update, scalar, extra-space, all-vertex gradient = {profile(b)}; full block={block(b,F(1))}')
assert profile(F(3,4))==(F(4,3),F(3,2),F(5,4),F(7,4))
assert block(F(3,4),F(1))==F(25,12)
assert block(F(1,2),F(1))==2
for b0 in range(1,101):
    b=F(b0,100)
    assert block(b,b)==F(9,4)*b
    for g0 in range(1,101):
        g=F(g0,100)
        assert block(b,g) >= 2*g
        assert block(b,g) <= 2*b+2*g  # no slower than repeated scalar calls
b=(1+sqrt(3))/4
print(f'balanced beta={b:.9f}, exponent={2*b:.9f}')
s=log2(7); b=2/(5-s)
print(f'Strassen balanced beta={b:.9f}, exponent={2*b:.9f}')
print('PASS: 10,000 rational block profiles and 100 continuity checks.')
