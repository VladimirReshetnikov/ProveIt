"""Positive simultaneous Dirichlet certificates at centres 1 + i*t.

All acceptance arithmetic is integral or rational, including every phase.
For each q the convolution inverse is a candidate only. The verifier
recomputes the Gaussian-rational centres, error and residual independently
of the matrix solver. Run with --write to regenerate the candidate records.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, gcd
from pathlib import Path
import argparse
import json

ZERO = (Q(0), Q(0))
ONE = (Q(1), Q(0))
PRECISION = 56
GRID = 1 << PRECISION


def add(x,y):
    return x[0]+y[0], x[1]+y[1]


def neg(x):
    return -x[0], -x[1]


def sub(x,y):
    return add(x,neg(y))


def mul(x,y):
    return x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]


def scale(x,r):
    return x[0]*r, x[1]*r


def invert(x):
    d = x[0]**2+x[1]**2
    return x[0]/d, -x[1]/d


def l1(x):
    return abs(x[0])+abs(x[1])


def snap(x):
    return Q(x*GRID//1,GRID)


def snapz(x):
    return snap(x[0]),snap(x[1])


def vector_sum(xs):
    val = ZERO
    for x in xs:
        val = add(val,x)
    return val


def log_series(r,count):
    x = (r-1)/(r+1)
    return 2*sum(x**(2*i+1)/(2*i+1) for i in range(count))


LOG_COUNT = 18
LOG_TWO = log_series(Q(2),LOG_COUNT)


@lru_cache(None)
def phase(n,t):
    k = n.bit_length()-1
    a = snap(k*LOG_TWO + log_series(Q(n,2**k),LOG_COUNT))
    # On [1,2], the omitted atanh tail is bounded by 9^(-LOG_COUNT).
    angle_err = abs(t)*(Q(k+1,9**LOG_COUNT) + Q(1,GRID))
    angle = -t*a
    d = 1
    while d < abs(angle):
        d *= 2
    z = (Q(0), angle/d)
    term = s = ONE
    degree = 18
    for j in range(1,degree+1):
        term = scale(mul(term,z),Q(1,j))
        s = add(s,term)
    s = snapz(s)
    err = Q(2,factorial(degree+1))+Q(2,GRID)
    while d > 1:
        assert err <= 1
        s = snapz(mul(s,s))
        err = 3*err+Q(2,GRID)
        d //= 2
    return scale(s,Q(1,n)), (err+angle_err)/n


def unit_group(q):
    return [i for i in range(q) if gcd(i,q)==1]


@lru_cache(None)
def truncation(q,t,N):
    if not (q >= 1 and N >= 1 and N % q == 0):
        raise ValueError("invalid modulus or cutoff")
    units = unit_group(q)
    g = len(units)
    prefix = dict.fromkeys(units,ZERO)
    error = Q(0)
    for i in range(1,N+1):
        if (u:=i % q) in prefix:
            z,e = phase(i,t)
            prefix[u] = add(prefix[u],z)
            error += e
    prefix_sum = vector_sum(prefix.values())
    end, end_error = phase(N,t)
    correction = scale(add(mul((Q(-1),t),prefix_sum),scale(end,Q(g*N,q))),Q(1,g))
    U = [snapz(add(prefix[u],correction)) for u in units]
    # Truncation tail from periodic Abel at sigma=1.
    tail = Q(q,N)*(1+abs(t))*max(Q(1),abs(t))
    E = max(Q(1),abs(t))*error + Q(g*N,q)*end_error + Q(2*g,GRID)+tail
    D = 1+8*q*(5+abs(t))**2
    return U,E,D


def multiplication_table(q):
    G = unit_group(q)
    idx = {u:i for i,u in enumerate(G)}
    return [[idx[u*pow(v,-1,q) % q] for v in G] for u in G]


def inverse(q,U):
    G = unit_group(q)
    A = [[U[c] for c in row]+[(Q(u==1%q),Q(0))]
         for row,u in zip(multiplication_table(q),G)]
    size = len(A)
    for j in range(size):
        k = next(i for i in range(j,size) if A[i][j]!=ZERO)
        A[j],A[k] = A[k],A[j]
        z = invert(A[j][j])
        A[j] = [mul(z,a) for a in A[j]]
        for i in range(size):
            if i!=j:
                b = A[i][j]
                A[i] = [sub(u,mul(b,v)) for u,v in zip(A[i],A[j])]
    return [snapz(row[-1]) for row in A]


def residual_info(q,t,N,V):
    U,E,D = truncation(q,t,N)
    G = unit_group(q)
    if len(U)!=len(V) or not any(z!=ZERO for z in V):
        raise ValueError("invalid inverse")
    R = sum(l1(sub((Q(u==1%q),Q(0)),
                   vector_sum(mul(U[c],v) for c,v in zip(row,V))))
            for row,u in zip(multiplication_table(q),G))
    return (1-R)/sum(map(l1,V))-E,D


def verify(rec):
    q,t,N = rec["q"],Q(rec["t"]),rec["N"]
    V = [(Q(a),Q(b)) for a,b in rec["inverse"]]
    p,D = residual_info(q,t,N,V)
    r,eta = Q(rec["radius"]),Q(rec["margin"])
    return 0<r<=Q(1,8) and 0<eta<=p-D*r


def produce(q,t,N):
    V = inverse(q,truncation(q,Q(t),N)[0])
    p,D = residual_info(q,Q(t),N,V)
    eta = Q(p*128//1,256)
    r = min(eta/D,Q(1,8))
    rec = dict(q=q,t=t,N=N,inverse=[[str(a),str(b)] for a,b in V],
               radius=str(r),margin=str(eta))
    assert verify(rec)
    return rec


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true")
    args = parser.parse_args()
    output = Path(__file__).with_name("complex-disks.json")
    if args.write:
        data = [produce(q,t,64*q) for q in [1,3,4,5,8] for t in [1,2,3]]
        output.write_text(json.dumps(data,indent=2)+"\n")
    data = json.loads(output.read_text())
    for record in data:
        assert verify(record)
        assert not verify({**record,"margin":"1024"})
        inverse_bad = [row[:] for row in record["inverse"]]
        inverse_bad[0][0] = str(Q(inverse_bad[0][0])+64)
        assert not verify({**record,"inverse":inverse_bad})
    print(f"{len(data)} positive nonreal-centre certificates, {2*len(data)} corruptions rejected")
