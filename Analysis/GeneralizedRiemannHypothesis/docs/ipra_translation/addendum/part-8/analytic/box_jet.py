"""Exact rational certificates for all characters modulo 1, 3, 4, 5, 8.

Run python3 box_jet.py to regenerate the archived coverage summary.
Python integers and fractions form the trusted arithmetic of this finite replay.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, factorial, gcd
import json

PRECISION = 600
S = 1 << PRECISION
LOG_SCALE = 1 << 88
ORDER = 12
DEGREE = 164
RADIUS = 4
UPPER = 3
PHASES = ((1, 0), (0, 1), (-1, 0), (0, -1))

def floor_q(x):
    return x.numerator // x.denominator

@lru_cache(maxsize=None)
def scaled_log(n):
    k = n.bit_length()-1
    y = Q(n-(1<<k), n+(1<<k))
    def logseries(t):
        v = t
        total = Q(0)
        for j in range(34):
            total += v / (2*j+1)
            v *= t*t
        return 2*total
    return floor_q((k*logseries(Q(1,3))+logseries(y))*LOG_SCALE)

@lru_cache(maxsize=None)
def exponential_coefficients(n):
    log_n = scaled_log(n)
    c = S
    result = [c]
    for j in range(1, DEGREE+1):
        c = -(c*log_n) // (LOG_SCALE*j)
        result.append(c)
    return result

def convolute(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return c

def bernoulli_numbers():
    b=[Q(1)]
    for j in range(1, ORDER+1):
        b.append(-sum(comb(j+1,i)*v for i,v in enumerate(b))/(j+1))
    return b

def characters(q):
    units=[i for i in range(q) if gcd(q,i)==1]
    for digits in product(range(4), repeat=len(units)-1):
        chi=dict(zip([1%q]+[i for i in units if i!=1%q],(0,)+digits))
        if all((chi[a]+chi[b])%4==chi[a*b%q] for a in units for b in units):
            yield chi

def build(q,chi):
    nmax = 8*q*ORDER
    length = DEGREE+ORDER+2
    result = [[0]*length for _ in range(2)]
    periodic = [PHASES[chi[n]] if n in chi else (0,0) for n in range(q)]
    principal = all(x==0 for x in chi.values())
    shift = int(principal)
    # Head, rounded once in each real/imaginary component per term.
    for n in range(1,nmax+1):
        for axis,phase in enumerate(periodic[n%q]):
            if phase:
                for j,c in enumerate(exponential_coefficients(n)):
                    result[axis][j+shift] += phase*(c//n)
    b = bernoulli_numbers()
    rises=[Q(1)]
    edge=[[Q(0)]*(ORDER+1) for _ in range(2)]
    if principal:
        edge[0][0]=Q(len(chi),q)
    for j in range(1,ORDER+1):
        for a in range(1,q+1):
            if a%q not in chi: continue
            alpha=Q(a,q)
            bern=sum(comb(j,i)*t*alpha**(j-i) for i,t in enumerate(b[:j+1]))
            weight=(-1)**j*Q(q**(j-1),nmax**j*factorial(j))*bern
            for axis,phase in enumerate(periodic[a%q]):
                if phase:
                    for i,t in enumerate(rises):
                        edge[axis][i+shift] += phase*weight*t
        rises=convolute(rises,[Q(j), Q(1)])
    for axis in range(2):
        e=convolute(edge[axis],exponential_coefficients(nmax))
        for j,c in enumerate(e):
            result[axis][j]+=floor_q(c)
    # Error in the sum-norm of the two Gaussian components.  Every character
    # is Gaussian here, so the head cost is at most one per unit residue.
    p=ORDER; r=RADIUS; d=DEGREE
    h=nmax.bit_length()
    ell=Q(1,LOG_SCALE)+3*(h+1)*Q(1,9)**34
    tail=2*Q((r*h)**(d+1),factorial(d+1))
    coef_round=Q(4*nmax*(d+1)*r**d,S)
    exp_err=16*nmax*ell+2*(tail+coef_round)
    # Sum of the moduli of the complex coefficients on |z|<=r.
    edge_size=sum(abs(t)*r**j for comp in edge for j,t in enumerate(comp))
    head_round=Q(nmax*(d+1)*r**(d+shift),S)
    end_round=Q(2*length*r**(length-1),S)
    # Euclidean error bound, valid up to the left edge Re(s)=1/2.
    # Use N^(1-Re s)<=N, |s|<=5, and denominator >=1 in the integral.
    em=r*nmax*Q(q*(5+p),nmax)**p
    error=em+(r*nmax+edge_size)*exp_err+head_round+end_round
    assert r*h<=Q(d+2,2) and r*ell<=Q(1,4)
    assert nmax < 1<<30 and error<Q(1,1000)
    return result,error

def value_and_change(polys, x, y, radius):
    # Fixed-point complex Horner.  At each rounding the sum-norm error
    # is at most 2/S.  radius bounds |delta Re|+|delta Im|.
    scale = 1 << max(x.denominator.bit_length()-1,y.denominator.bit_length()-1)
    assert (x*scale).denominator==(y*scale).denominator==1
    X,Y=int(x*scale),int(y*scale)
    ra=int(radius*S)
    assert Q(ra,S)==radius
    center_l1=int((abs(x)+abs(y))*S)
    a=b=0
    err=0
    for A,B in reversed(list(zip(*polys))):
        err=((center_l1+ra)*err+ra*(abs(a)+abs(b))+S-1)//S+2
        a,b=(a*X-b*Y)//scale+A,(a*Y+b*X)//scale+B
    return Q(max(abs(a),abs(b))-err,S)

def cover(polys, error):
    target=Q(1,128)
    # Test both positive and negative heights directly (complex characters).
    result=[]
    def visit(x, y, dx,dy, depth):
        lower=value_and_change(polys,x,y,dx+dy)-error
        if lower>=target:
            result.append((depth,lower))
            return
        if depth>=14:
            raise ValueError(f"no certificate at {x}+{y}i (z=s-1)")
        if dx>=dy:
            for sign in [-1,1]:
                visit(x+sign*dx/2,y,dx/2,dy,depth+1)
        else:
            for sign in [-1,1]:
                visit(x,y+sign*dy/2,dx,dy/2,depth+1)
    visit(Q(1,4), Q(0), Q(3,4), Q(UPPER), 0)
    worst=min(v for _,v in result)
    return dict(leaves=len(result),depth=max(d for d,_ in result),
                certified_lower_1024=floor_q(worst*1024))

def main():
    records=[]
    for q in (1,3,4,5,8):
        chars=list(characters(q))
        assert len(chars)==sum(gcd(a,q)==1 for a in range(q))
        for chi in chars:
            poly,err=build(q,chi)
            row=dict(q=q, phases=[chi.get(a,-1) for a in range(q)],
                     em_model_error_ceiling_2pow40=-floor_q(-err*(1<<40)))
            row.update(cover(poly,err)); records.append(row)
    print(json.dumps(records,indent=2))

if __name__=="__main__":
    main()
