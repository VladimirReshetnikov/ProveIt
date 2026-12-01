"""Exact verification of restricted Fock uncrossing by recursive modes.
Run from any directory. Python 3.9+; standard library only.
"""
from functools import lru_cache
from collections import Counter, defaultdict
from math import comb, factorial
import json
from pathlib import Path

def binom(n,k):
    if k<0:return 0
    if n>=0:return comb(n,k) if k<=n else 0
    return (-1)**k*comb(-n+k-1,k)

@lru_cache(None)
def partitions(n,lo=1):
    if n==0:return ((),)
    return tuple((i,)+q for i in range(lo,n+1) for q in partitions(n-i,i))

def valid(mu,p):
    return all(i%p for i in mu) and all(v<p for v in Counter(mu).values())

def add(out,inp,c,p):
    for a,b in inp.items():
        out[a]=(out.get(a,0)+c*b)%p
        if not out[a]:del out[a]

@lru_cache(None)
def mode_monomial(mu,r,nu,p):
    E=sum(nu)
    target=E+r
    if target<0:return ()
    if not mu:return ((nu,1),) if r==0 else ()
    n,rest=mu[0],mu[1:]
    out={}
    # O2: creators to the left, then annihilator on original input.
    for l in range(n,target+1):
        c=binom(l-1,n-1)%p
        if c==0 or l%p==0:continue
        for tau,d in mode_monomial(rest,r-l,nu,p):
            new=tuple(sorted(tau+(l,)))
            if valid(new,p):add(out,{new:d},c,p)
    for k,v in Counter(nu).items():
        c=(binom(-k-1,n-1)*k*v)%p
        if not c:continue
        nn=list(nu);nn.remove(k)
        add(out,dict(mode_monomial(rest,r+k,tuple(nn),p)),c,p)
    return tuple(sorted(out.items()))

def apply_mode(a,r,f,p):
    out={}
    for mu,c in a.items():
        for nu,d in f.items():add(out,dict(mode_monomial(mu,r,nu,p)),c*d,p)
    return out

def a_poly(mu,p):
    a={():1}
    for n in mu:
        b={}
        for tau,c in a.items():
            for j in range(1,n+1):
                # Keep formal state polynomials; no quotient reduction here.
                new=tuple(sorted(tau+(j,)))
                add(b,{new:1},c*(-1)**(n-1)*comb(n,j),p)
        a=b
    return a

def zpart(mu):
    out=1
    for k,v in Counter(mu).items():out*=k**v*factorial(v)
    return out

def Q(mu,nu,s,beta,p,reverse=False):
    h=sum(mu)
    a=a_poly(mu,p)
    b={nu:pow(zpart(nu),-1,p)}
    out={}
    for i in range(2*h+1):
        ai={tau:(c*binom(sum(tau)+h,i))%p for tau,c in a.items()}
        r=s-h+i
        if reverse:
            first=apply_mode(ai,r,{beta:1},p)
            final=apply_mode(b,-r,first,p)
        else:
            first=apply_mode(b,-r,{beta:1},p)
            final=apply_mode(ai,r,first,p)
        add(out,final,(-1)**i,p)
    return out

def rank(M,p):
    A=[list(row) for row in M];r=0
    for j in range(len(A[0])):
        pivot=next((i for i in range(r,len(A)) if A[i][j]%p),None)
        if pivot is None:continue
        A[r],A[pivot]=A[pivot],A[r]
        c=pow(A[r][j],-1,p)
        A[r]=[(v*c)%p for v in A[r]]
        for i in range(len(A)):
            if i!=r:
                c=A[i][j]
                A[i]=[(x-c*y)%p for x,y in zip(A[i],A[r])]
        r+=1
        if r==len(A):break
    return r

def check(p,h,E):
    ms=[mu for mu in partitions(h) if valid(mu,p)]
    bs=[b for b in partitions(E) if valid(b,p)]
    if not ms or not bs:return None
    vals={};total={};locality=True
    for x,mu in enumerate(ms):
        for v,nu in enumerate(ms):
            for y,beta in enumerate(bs):
                summed={}
                for s in range(-E-h-1,E+h+2):
                    q=Q(mu,nu,s,beta,p)
                    assert q==Q(mu,nu,s,beta,p,True),(p,h,E,mu,nu,s,beta,"locality")
                    if abs(s)>E+h:assert not q,"support"
                    add(summed,q,1,p)
                    for u,alpha in enumerate(bs):vals[s,x,y,u,v]=q.get(alpha,0)
                assert summed==({beta:1} if x==v else {}),(p,h,E,mu,nu,beta,"identity",summed)
    ranks=[]
    def count(n):return sum(valid(q,p) for q in partitions(n)) if n>=0 else 0
    for s in range(-E-h,E+h+1):
        R=[[vals[s,x,y,u,v] for u in range(len(bs)) for v in range(len(ms))] for x in range(len(ms)) for y in range(len(bs))]
        C=[[vals[s,x,y,u,v] for y in range(len(bs)) for v in range(len(ms))] for x in range(len(ms)) for u in range(len(bs))]
        rr,cc=rank(R,p),rank(C,p)
        rb=sum(count(E-h+s+i) for i in range(2*h+1))
        cb=sum(count(E+h-s-i) for i in range(2*h+1))
        assert rr<=rb and cc<=cb,(s,rr,rb,cc,cb)
        ranks.append([s,rr,cc,rb,cb])
    return {"p":p,"h":h,"E":E,"label_dim":len(ms),"state_dim":len(bs),"ranks":ranks}

def check_cumulative(p,H,E):
    ms=[mu for h in range(1,H+1) for mu in partitions(h) if valid(mu,p)]
    bs=[b for e in range(E+1) for b in partitions(e) if valid(b,p)]
    S=H+E
    vals={}
    for x,mu in enumerate(ms):
        for v,nu in enumerate(ms):
            if sum(mu)!=sum(nu):continue
            for y,beta in enumerate(bs):
                summed={}
                for s in range(-S,S+1):
                    q=Q(mu,nu,s,beta,p)
                    assert q==Q(mu,nu,s,beta,p,True),(p,H,E,mu,nu,s,beta,"locality")
                    add(summed,q,1,p)
                    for u,alpha in enumerate(bs):
                        value=q.get(alpha,0)
                        if value:vals[s,x,y,u,v]=value
                assert summed==({beta:1} if x==v else {}),(p,H,E,mu,nu,beta,"sum",summed)
    def dim(n):return sum(valid(q,p) for k in range(n+1) for q in partitions(k)) if n>=0 else 0
    ranks=[]
    for s in range(-S,S+1):
        R=[[vals.get((s,x,y,u,v),0) for u in range(len(bs)) for v in range(len(ms))] for x in range(len(ms)) for y in range(len(bs))]
        C=[[vals.get((s,x,y,u,v),0) for y in range(len(bs)) for v in range(len(ms))] for x in range(len(ms)) for u in range(len(bs))]
        rr,cc=rank(R,p),rank(C,p)
        rb,cb=H*(H+2)*dim(S+s),H*(H+2)*dim(S-s)
        assert rr<=rb and cc<=cb
        ranks.append([s,rr,cc,rb,cb])
    return {"kind":"cumulative","p":p,"H":H,"E":E,"label_dim":len(ms),"state_dim":len(bs),"piece_count":2*S+1,"ranks":ranks}

if __name__=='__main__':
    runs=[]
    for p,h,E in [(2,1,1),(2,3,4),(2,8,8),(3,4,4),(3,5,4),(5,3,4)]:
        r=check(p,h,E);runs.append(r);print(json.dumps(r),flush=True)
    for p,H,E in [(2,8,8),(3,4,3),(5,3,4)]:
        r=check_cumulative(p,H,E);runs.append(r);print(json.dumps(r),flush=True)
    target = Path(__file__).resolve().parents[1] / 'verification' / 'recursive_results.json'
    target.parent.mkdir(exist_ok=True)
    target.write_text(json.dumps(runs, indent=2) + '\n')
