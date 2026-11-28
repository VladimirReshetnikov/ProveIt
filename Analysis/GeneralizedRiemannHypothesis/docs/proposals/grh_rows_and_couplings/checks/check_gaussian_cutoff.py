from fractions import Fraction
from itertools import product
from math import isqrt

def norm(z):
    return z[0]**2+z[1]**2
def mul(z,w):
    return z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0]
def gcd(z,w):
    while w != (0,0):
        a,b = mul(z,(w[0],-w[1]))
        n = norm(w)
        p,q = mul(((2*a+n)//(2*n),(2*b+n)//(2*n)),w)
        z,w = w,(z[0]-p,z[1]-q)
    return z
def residue(z):
    return (z[0]+2*z[1])%5
def check(h):
    units = [(0,1),(0,-1),(1,0),(-1,0)]
    rad=isqrt(h)
    coords=[z for z in product(range(-rad,rad+1),repeat=2) if norm(z)<=h]
    gens=[z for z in coords if norm(z)>0 and z==min(mul(u,z) for u in units)]
    partial=[sum((Fraction(1,norm(z)**2) for z in gens if norm(z)<=b),Fraction()) for b in range(h+1)]
    rows=[v for v in product(range(5),repeat=2) if any(v)]
    lines=0
    for v,w in product(coords,repeat=2):
        d=norm(v)+norm(w)
        if not 1<=d<=h or norm(gcd(v,w))!=1: continue
        if (v,w)!=min((mul(u,v),mul(u,w)) for u in units): continue
        lines+=1
        direct=Fraction()
        for z in gens:
            if d*norm(z)>h: continue
            x,y=residue(mul(z,v)),residue(mul(z,w))
            killed=sum((a*x+b*y)%5==0 for a,b in rows)
            direct+=Fraction(killed,24*(d*norm(z))**2)
        kernels=(Fraction(4,24)*partial[h//d]+Fraction(20,600)*partial[h//(5*d)])/d**2
        assert direct==kernels
    return lines
if __name__=="__main__":
    result=[check(h) for h in (1,2,5,10,16,24)]
    assert result==[2,6,22,94,206,486]
    print(result)
