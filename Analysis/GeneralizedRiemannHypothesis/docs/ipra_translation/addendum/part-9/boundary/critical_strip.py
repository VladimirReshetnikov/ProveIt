"""Exact integer/rational boundary and winding certificates. Python 3.10+, no dependencies."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, factorial, gcd
import argparse
import json
from pathlib import Path

S = 1 << 320
D = 128
P = 16
I = ((1, 0), (0, 1), (-1, 0), (0, -1))
MODEL_UNITS = S >> 20   # uniform Euclidean error; bounded below in check_model
MIN_UNITS = S >> 16
def cmul(a, b):
    x,y=a
    u,v=b
    return x*u-y*v, x*v+y*u

def product_grid(a,b):
    x,y=cmul(a,b)
    return x//S,y//S

def add(a,b):
    return a[0]+b[0],a[1]+b[1]

def norm1(a):
    return abs(a[0])+abs(a[1])

def floor(a):
    return a.numerator//a.denominator

@lru_cache(None)
def log_grid(n):
    k=n.bit_length()-1
    def series(t):
        total=Q(0)
        power=t
        t2=t*t
        for j in range(80):
            total+=power/(2*j+1)
            power*=t2
        return 2*total
    return floor(S*(k*log2_series()+series(Q(n-(1<<k),n+(1<<k)))))

@lru_cache(None)
def log2_series():
    return sum((Q(2,(2*j+1)*3**(2*j+1)) for j in range(80)),Q(0))

@lru_cache(None)
def real_row(n):
    l=log_grid(n)
    a=S
    row=[a]
    for k in range(1,D+1):
        a=(-a*l)//(k*S)
        row.append(a)
    return row

@lru_cache(None)
def phase(n,j):
    # Exponential of -i*j*l / 256, then eight squarings.
    v=-j*log_grid(n)
    term=(S,0)
    acc=term
    for k in range(1,52):
        a,b=term
        den=256*k*S
        term=(-b*v//den,a*v//den)
        acc=add(acc,term)
    for _ in range(8):
        acc=product_grid(acc,acc)
    return acc

def bernoulli():
    b=[Q(1)]
    for j in range(1,P+1):
        b.append(-sum(comb(j+1,k)*v for k,v in enumerate(b))/(j+1))
    return b

@lru_cache(None)
def periodic_bern(q,e):
    a=Q(e,q)
    b=bernoulli()
    return [sum(comb(j,k)*b[k]*a**(j-k) for k in range(j+1))
            for j in range(P+1)]

def characters(q):
    units=[a for a in range(q) if gcd(a,q)==1]
    lead=1%q
    result=[]
    for digits in product(range(4),repeat=len(units)-1):
        chi=dict(zip([lead]+[a for a in units if a!=lead],(0,)+digits))
        if all((chi[a]+chi[b])%4==chi[a*b%q] for a in units for b in units):
            result.append(chi)
    assert len(result)==len(units)
    return result

def linear(poly,constant):
    out=[(0,0)]*(len(poly)+1)
    for i,c in enumerate(poly):
        out[i]=add(out[i],cmul(c,constant))
        out[i+1]=add(out[i+1],c)
    return out

def check_model(q,n,edge_size):
    # Euclidean bounds; 1/S errors per component of a complex rounding cost 2/S.
    h=n.bit_length()
    logerr=Q(1,S)+3*(h+1)*Q(1,9)**80
    # Taylor at |j*l/256| < 1, rounded recurrence, then eight squares.
    phase_err=3*Q(1,factorial(52))+Q(6*52,S)
    for _ in range(8):
        assert phase_err<1
        phase_err=3*phase_err+Q(2,S)
    phase_err+=16*logerr
    # real_row uses powers of the rounded log. exp(l)<=n bounds roundoff.
    exp_err=2*Q((2*h)**(D+1),factorial(D+1))+Q(n*(D+1)*2**D,S)+8*n*n*logerr
    assert 2*(2*h)<=D+2 and 16*h<=256 and 2*logerr< Q(1,2)
    term_err=(n*n+1)*phase_err+2*exp_err
    # Head division rounds real and imaginary components once each.
    head=17*n*(term_err+Q(2*(D+1)*2**D,S))
    edge=edge_size*term_err+Q(2*(D+P+2)*2**(D+P+1),S)
    em=17*n*Q(q*(17+P),n)**P
    assert head+edge+em < Q(MODEL_UNITS,S)
    return head+edge+em

@lru_cache(None)
def heads_by_residue(q,j):
    n=256*q
    h=[[[0,0] for _ in range(D+1)] for _ in range(q)]
    for v in range(1,n+1):
        if gcd(v,q)!=1: continue
        a,b=phase(v,j)
        den=v*S
        row=h[v%q]
        for pos,c in enumerate(real_row(v)):
            row[pos][0]+=a*c//den
            row[pos][1]+=b*c//den
    return h

def model(q,chi,j):
    n=256*q
    principal=all(k==0 for k in chi.values())
    rows=heads_by_residue(q,j)
    head=[(0,0)]*(D+1)
    for a,k in chi.items():
        head=[add(v,cmul(pair,I[k])) for v,pair in zip(head,rows[a])]
    if principal: head=linear(head,(0,j))
    edge=[(Q(0),Q(0)) for _ in range(P+1)]
    rising=[(1,0)]
    for k in range(1,P+1):
        step=(Q(0),Q(0))
        for a in range(1,q+1):
            if a%q in chi:
                val=(-1)**k*Q(q**(k-1),factorial(k)*n**k)*periodic_bern(q,a)[k]
                x,y=I[chi[a%q]]
                step=add(step,(x*val,y*val))
        for t,coeff in enumerate(rising):
            edge[t]=add(edge[t],cmul(coeff,step))
        rising=linear(rising,(k,j))
    if principal:
        edge=linear(edge,(0,j))
        edge[0]=add(edge[0],(Q(len(chi),q),0))
    while len(edge)>1 and edge[-1]==(0,0):edge.pop()
    assert len(edge)<=P+1
    edge_size=sum(norm1(c)*2**i for i,c in enumerate(edge))
    check_model(q,n,edge_size)
    a,b=phase(n,j)
    exact=[(Q(0),Q(0))]*(len(edge)+D)
    for i,c in enumerate(edge):
        u,v=cmul(c,(Q(a,S),Q(b,S)))
        for k,t in enumerate(real_row(n)):
            exact[i+k]=add(exact[i+k],(u*t,v*t))
    out=[(floor(x),floor(y)) for x,y in exact]
    for k,c in enumerate(head):
        out[k]=add(out[k],c)
    return out

def evaluate(poly,z,radius=0):
    x,y=z
    a=b=e=0
    size=abs(x)+abs(y)+radius
    for u,v in reversed(poly):
        e=(size*e+radius*(abs(a)+abs(b))+S-1)//S+2
        a,b=(x*a-y*b)//S+u,(x*b+y*a)//S+v
    return (a,b),e

def ray_cross(a,b):
    x,y=a
    u,v=b
    det=x*v-u*y
    if y<=0<v and det>0: return 1
    if v<=0<y and det<0: return -1
    return 0

def rectangle(poly,left,right):
    # w=s-(1+ij), 0<=Im(w)<=1.  Evaluate a counterclockwise path.
    nodes=[(left,0),(right,0),(right,S),(left,S),(left,0)]
    vertices=[]
    margins=[]
    @lru_cache(None)
    def at(z):return evaluate(poly,z)[0]
    def edge(z,w,level):
        mid=((z[0]+w[0])//2,(z[1]+w[1])//2)
        radius=norm1((mid[0]-z[0],mid[1]-z[1]))
        c,e=evaluate(poly,mid,radius)
        va,vb=at(z),at(w)
        euclid_to_l1=2*MODEL_UNITS
        loss=max(e+euclid_to_l1,
                 norm1((va[0]-c[0],va[1]-c[1])),
                 norm1((vb[0]-c[0],vb[1]-c[1])))
        lower=max(map(abs,c))-loss
        if lower>=MIN_UNITS:
            vertices.append(va)
            margins.append(lower)
            return
        if level>=25: raise ValueError(f"edge unresolved at {(z,w)}")
        edge(z,mid,level+1)
        edge(mid,w,level+1)
    for z,w in zip(nodes,nodes[1:]):edge(z,w,0)
    winding=sum(ray_cross(z,w) for z,w in zip(vertices,vertices[1:]+vertices[:1]))
    return [winding,len(vertices),min(margins)*65536//S]

def compute():
    rows=[]
    for q in (1,3,4,5,8):
        for chi in characters(q):
            cells=[]
            for j in range(16):
                poly=model(q,chi,j)
                inside=rectangle(poly,-3*S//4,-S//4)
                right=rectangle(poly,-S//4,S)
                assert inside[0] in (0,1) and right[0]==0,(q,chi,j,inside,right)
                cells.append([inside,right])
            rows.append(dict(q=q,phases=[chi.get(a,-1) for a in range(q)],cells=cells))
    return rows

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--check',type=Path)
    args=ap.parse_args()
    if not __debug__: raise SystemExit('Use Python without -O')
    rows=compute()
    if args.check:
        assert rows==json.loads(args.check.read_text())
        print(f'{len(rows)} character tables, {sum(2*len(r["cells"]) for r in rows)} rectangles, all winding and margin records reproduced.')
    else:print(json.dumps(rows,separators=(',',':')))
