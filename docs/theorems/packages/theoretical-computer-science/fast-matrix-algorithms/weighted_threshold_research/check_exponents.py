"""Rational certificates for the two AF-F16 instantiations and all exponents."""
from fractions import Fraction as F

def point(x):
    x = F(x); return x, x

def add(a,b): return a[0]+b[0],a[1]+b[1]
def neg(a): return -a[1],-a[0]
def sub(a,b): return add(a,neg(b))
def scale(a,c):
    c=F(c)
    return (a[0]*c,a[1]*c) if c>=0 else (a[1]*c,a[0]*c)
def div(a,b):
    assert b[0]>0 and a[0]>=0
    return a[0]/b[1],a[1]/b[0]
def ln(x,terms=160):
    x=F(x)
    assert x>0
    if x<1: return neg(ln(1/x,terms))
    t=(x-1)/(x+1)
    total=F(0); power=t
    for k in range(terms):
        total += power/F(2*k+1)
        power *= t*t
    low=2*total
    # power is t^(2*terms+1); denominators in the tail only increase.
    tail=2*power/(F(2*terms+1)*(1-t*t))
    return low,low+tail

def entropy(x):
    x=F(x)
    return add(scale(ln(x),-x),scale(ln(1-x),x-1))

def params(c,t):
    c,t=F(c),F(t)
    l4=ln(4)
    num=scale(ln((c-1)/9),t)
    gamma=div(num,l4)
    q=div(add(entropy(t),scale(ln(9),t)),l4)
    denom=add(sub(sub(scale(ln(10),c),scale(entropy(1/c),c/2)),scale(ln(3),c-1)),num)
    R=div(l4,denom)
    return gamma,q,R

def show(name,b): print(f'{name}: [{float(b[0]):.12f}, {float(b[1]):.12f}]')

a=F('0.027'); eta=F('0.0684'); delta=a*eta
p1=params(22,'0.112'); p2=params(19,'0.1')
for name,p in [('pivot',p1),('aggregation',p2)]:
    for label,b in zip(['gamma','q','R'],p): show(name+' '+label,b)
assert p1[0][0]>eta and p1[1][1]<F('.431') and p1[2][0]>F('.05402')
assert p2[0][0]<F('.05')<p2[0][1]  # exact: log(2)/log(4)=1/2
assert p2[1][1]<F('.4') and p2[2][0]>F('.06')
assert 2*a==F('.054')<p1[2][0]
assert F('2.1')*a<F('.06')<p2[2][0]
assert 2*F('.431')+2*eta<1
savings={
    'prime selection': 3-div(ln(7),ln(2))[1]-3*a,
    'pivot preprocess (certified lower bound)': a*(2*p1[0][0]-eta),
    'pivot queries (rounded bound)':a*(1-2*F('.431')-eta),
    'pivot scans':delta,
    'heavy preprocessing': a*F('.105'),
    'heavy queries':a*F('.16'),
    'light enumeration':a*F('.1'),
    'pivot input construction':1-a*(2+eta),
    'heavy input construction':1-F('2.1')*a,
    'certificate scan':a,
}
for label,s in savings.items():
    assert s>=delta,(label,s,delta)
    print(f'{label:39s}: saving >= {float(s):.10f}')
assert delta==F('0.0018468')
assert 3-delta==F('2.9981532')<F('2.9982')
assert 3-a/10==F('2.9973')
print('All exact rational inequalities certified.')
