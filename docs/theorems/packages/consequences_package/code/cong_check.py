# Numerical sanity checks for the congruent-number section.
# Requires cypari2.  Run: python3 cong_check.py [N]
import sys, math
from itertools import product
import cypari2
pari = cypari2.Pari(); pari.allocatemem(10**9)
pari.default("realprecision", 38)

def squarefree(n):
    p=2
    while p*p<=n:
        if n%(p*p)==0: return False
        p+=1
    return True
def odd_primes(n):
    r=[];m=n
    p=3
    while m%2==0: m//=2
    while p*p<=m:
        if m%p==0:
            r.append(p)
            while m%p==0: m//=p
        p+=2
    if m>1: r.append(m)
    return r
def count(a,b,c,m):
    # number of (x,y,z) in Z^3 with a x^2 + b y^2 + c z^2 = m
    tot=0
    X=math.isqrt(m//a)
    for x in range(-X,X+1):
        r1=m-a*x*x
        Z=math.isqrt(r1//c)
        for z in range(-Z,Z+1):
            r2=r1-c*z*z
            if r2%b: continue
            y2=r2//b; y=math.isqrt(y2)
            if y*y==y2: tot+= 1 if y==0 else 2
    return tot
def tunnell(n):
    if n%2: return count(2,1,32,n) - count(2,1,8,n)//2, count(2,1,8,n)%2
    m=n//2
    return count(4,1,32,m) - count(4,1,8,m)//2, count(4,1,8,m)%2

def legendre(a,p): return int(pari.kronecker(a,p))
def monsky(n):
    P=odd_primes(n); t=len(P)
    A=[[0]*t for _ in range(t)]
    for i in range(t):
        for j in range(t):
            if i!=j: A[i][j]=1 if legendre(P[j],P[i])==-1 else 0
    for i in range(t): A[i][i]=sum(A[i][j] for j in range(t) if j!=i)%2
    D=lambda u:[[ (1 if legendre(u,P[i])==-1 else 0) if i==j else 0 for j in range(t)] for i in range(t)]
    add=lambda X,Y:[[ (X[i][j]+Y[i][j])%2 for j in range(t)] for i in range(t)]
    T=lambda X:[[X[j][i] for j in range(t)] for i in range(t)]
    D2,Dm2,Dm1=D(2),D(-2),D(-1)
    if n%2: blocks=[[add(A,D2),D2],[D2,add(A,Dm2)]]
    else:   blocks=[[D2,add(A,D2)],[add(T(A),D2),Dm1]]
    M=[blocks[0][0][i]+blocks[0][1][i] for i in range(t)]+[blocks[1][0][i]+blocks[1][1][i] for i in range(t)]
    if t==0: return 0
    rk=int(pari.matrank(pari.matrix(2*t,2*t,[pari.Mod(x,2) for row in M for x in row])))
    return 2*t-rk

N=int(sys.argv[1]) if len(sys.argv)>1 else 400
Om1=pari('ellinit([0,0,0,-1,0])').omega()[0]*2
print("Omega(E_1) =",Om1," = 2*varpi; varpi =",Om1/2)
bad=0; stats={}
for n in range(1,N+1):
    if not squarefree(n): continue
    E=pari.ellinit([0,0,0,-n*n,0])
    Emin=pari.ellminimalmodel(E)
    assert Emin.disc()==E.disc(), ("model not minimal",n)
    gr=pari.ellglobalred(E)
    cprod=int(gr[2]); cond=int(gr[0])
    c2=int(pari.elllocalred(E,2)[3]); kod2=int(pari.elllocalred(E,2)[1])
    t=len(odd_primes(n))
    assert cprod==c2*4**t, ("tamagawa",n,cprod,c2,t)
    Om=E.omega()[0]*2
    assert abs(float(Om*pari(n).sqrt()/Om1)-1)<1e-25, ("period",n)
    w=int(pari.ellrootno(E)); assert w==(1 if n%8 in (1,2,3) else -1)
    a,par=tunnell(n); assert par==0
    L=pari.ellL1(E) if hasattr(pari,'ellL1') else pari.lfun(E,1)
    varpi=Om1/2
    pred = varpi*a*a/(4*pari(n).sqrt()) if n%2 else varpi*a*a/(2*pari(n).sqrt())
    assert abs(float(L-pred))<1e-18, ("tunnell",n,L,pred)
    s=monsky(n)
    assert s%2==(0 if w==1 else 1), ("parity",n,s)
    rk=pari.ellrank(E)   # [lower, upper, sha2 info, points]
    lo,up=int(rk[0]),int(rk[1])
    assert up<=s, ("monsky vs pari upper",n,s,lo,up)
    if s==0: assert a!=0
    if a!=0:
        sha=16*L/(Om*cprod); shaI=round(float(sha))
        assert abs(float(sha)-shaI)<1e-12
        k=abs(a)//2**t; assert abs(a)%2**t==0 and k*k==shaI, ("sha",n,a,t,shaI)
        assert (k%2==1)==(s==0), ("sha2 vs monsky",n,k,s)
    if s==1: assert lo==1==up, ("s=1 but pari rank",n,lo,up)
    key=(n%8 in (5,6,7), s); stats[key]=stats.get(key,0)+1
    if n<=41 or (a!=0 and abs(a)//2**t>1 and n<300): print(n,"n mod 8 =",n%8,"cond",cond,"Kod2",kod2,"c2",c2,"tunnell a =",a,"monsky s =",s,"pari rank bounds",lo,up, "" if a==0 else "|Sha| = %d"%((abs(a)//2**t)**2))
print("all checks passed up to",N); print("counts by (n=5,6,7 mod 8?, s):",sorted(stats.items()))
