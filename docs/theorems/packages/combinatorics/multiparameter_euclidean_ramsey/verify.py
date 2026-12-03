#!/usr/bin/env python3
"""Exact finite-field certificates for the generic parameter-count theorem.
Only Python stdlib and NumPy are required. All arithmetic is mod the prime P.
"""
import argparse, json, math, random
from pathlib import Path
import numpy as np
P = 1000003
ROOT = Path(__file__).resolve().parent

def echelon(A, columns=None):
    A = np.array(A, dtype=np.int64, copy=True) % P
    n,m = A.shape; r=0; piv=[]
    for j in range(m if columns is None else columns):
        ix=np.flatnonzero(A[r:,j]);
        if not len(ix): continue
        k=r+int(ix[0]); A[[r,k]]=A[[k,r]]
        A[r]=(A[r]*pow(int(A[r,j]),-1,P))%P
        # Only the rows below are needed; integer products are < P^2.
        f=A[r+1:,j].copy()
        A[r+1:,j+1:]=(A[r+1:,j+1:]-f[:,None]*A[r,j+1:])%P
        A[r+1:,j]=0
        piv.append(j); r+=1
        if r==n: break
    return A,piv

def rank(A): return len(echelon(A)[1])

def dimensions(d): return d*(d+3)//2, d*(d+1)//2

def jets(d,m,data):
    """Return S, K[j], energy coefficients, augmented position rows."""
    S=[]; K=[[] for _ in range(m)]; E=[]; pos=[]
    pairs=[(i,j) for i in range(d+1) for j in range(i+1,d+1)]
    mons=[(i,j) for i in range(m) for j in range(i,m)]
    for a,bs in data:
        z=(1+sum(x*x for x in a))%P
        if z==0: raise ValueError('nonunit chart denominator')
        inv=pow(z,-1,P); inv2=inv*inv%P
        x=[2*u*inv%P for u in a]+[(z-2)*inv%P]; p=[1]+x
        vs=[]
        for b in bs:
            ab=sum(u*v for u,v in zip(a,b))%P
            v=[(2*b[j]*inv-4*a[j]*ab*inv2)%P for j in range(d-1)]+[4*ab*inv2%P]
            vs.append(v)
        pos.append(p)
        S.append([p[j]**2%P for j in range(1,d+1)]+[2*p[i]*p[j]%P for i,j in pairs])
        for l,v in enumerate(vs):
            w=[0]+v; K[l].append([(p[i]*w[j]-p[j]*w[i])%P for i,j in pairs])
        E.append([((1 if i!=j else pow(2,-1,P))*sum(u*v for u,v in zip(vs[i],vs[j])))%P for i,j in mons])
    return np.array(S,dtype=np.int64),np.array(K,dtype=np.int64),np.array(E,dtype=np.int64),np.array(pos,dtype=np.int64)

def matrix(d,m,data):
    S,K,E,pos=jets(d,m,data); D,G=dimensions(d); n=len(data); c=n-D
    assert n>=D and rank(pos)==d+1
    big=np.concatenate([S,*K,E],axis=1)
    R,piv=echelon(big,columns=D)
    if len(piv)!=D: raise ValueError('S rank deficient')
    Ks=[R[D:,D+l*G:D+(l+1)*G] for l in range(m)]
    energies=R[D:,D+m*G:]
    mons=[(i,j) for i in range(m) for j in range(i,m)]
    L=np.zeros((c*len(mons),G*m),dtype=np.int64)
    for k,(i,j) in enumerate(mons):
        L[k*c:(k+1)*c,j*G:(j+1)*G]=Ks[i]
        if i!=j: L[k*c:(k+1)*c,i*G:(i+1)*G]=Ks[j]
    B=energies.T.reshape(-1,1)
    return L,B

def make_data(d,m,n,rng):
    return [[[rng.randint(-20,20) for _ in range(d-1)], [[rng.randint(-20,20) for _ in range(d-1)] for j in range(m)]] for i in range(n)]

def test(d,m,n,data,kind):
    assert len({tuple(a) for a,b in data})==n
    S,K,E,pos=jets(d,m,data); D,G=dimensions(d)
    assert rank(pos)==d+1 and rank(S)==D
    if n==D:
        return [0,0,0] if kind=='positive' else None
    L,B=matrix(d,m,data); r=rank(L)
    if kind=='positive':
        if r==L.shape[0]: return [r,*L.shape]
    else:
        if r==L.shape[1] and rank(np.concatenate([L,B],axis=1))==r+1: return [r,*L.shape]
    return None

def generate(maxd=4):
    rng=random.Random(20261202); cert=[]
    for d in range(2,maxd+1):
        D,G=dimensions(d)
        for m in range(1,G+1):
            c=2*G//(m+1)
            for kind,n in [('positive',D+c),('negative',D+c+1)]:
                for tr in range(15):
                    data=make_data(d,m,n,rng)
                    try: result=test(d,m,n,data,kind)
                    except (AssertionError,ValueError): continue
                    if result is not None: break
                else:
                    print('FAIL',d,m,n,kind,flush=True); continue
                cert.append(dict(d=d,m=m,n=n,kind=kind,data=data,rank_shape=result))
                print(d,m,n,kind,result,flush=True)
    return cert

def main():
    ap=argparse.ArgumentParser(); ap.add_argument('--generate',action='store_true'); ap.add_argument('--maxd',type=int,default=6); args=ap.parse_args()
    assert P>2 and all(P%j for j in range(2,math.isqrt(P)+1)), 'P must be prime'
    if args.generate:
        cert=generate(args.maxd); (ROOT/'certificates.json').write_text(json.dumps(cert,separators=(',',':'))+'\n')
    else:
        cert=json.loads((ROOT/'certificates.json').read_text()); seen=set()
        for a in cert:
            d,m,n,kind=(a[k] for k in ('d','m','n','kind')); D,G=dimensions(d)
            assert 1<=m<=G and kind in ('positive','negative')
            assert n==D+2*G//(m+1)+(kind=='negative') and len(a['data'])==n
            assert all(len(x)==d-1 and len(bs)==m and all(len(b)==d-1 for b in bs) for x,bs in a['data'])
            assert (d,m,kind) not in seen
            r=test(d,m,n,a['data'],kind)
            assert r is not None and r==a['rank_shape']; seen.add((d,m,kind)); print(d,m,n,kind,r)
        print('Verified',len(cert),'exact modular certificates')
        for d in range(2,7):
            D,G=dimensions(d); assert all((d,m,k) in seen for m in range(1,G+1) for k in ('positive','negative'))
            print('complete dimension',d,True)
if __name__=='__main__': main()
