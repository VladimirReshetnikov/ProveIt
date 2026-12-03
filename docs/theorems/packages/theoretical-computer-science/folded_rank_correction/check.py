#!/usr/bin/env python3
"""Exact modular reference implementation. Naive polynomial multiplication/evaluation.
The paper replaces these kernels by FFT and fast multipoint evaluation over R/C.
No original matrix is accessed by decode().
"""
import random, json, itertools
P=1000000007

def inv(a):
    assert a%P
    return pow(a%P,P-2,P)

def conv(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]=(c[i+j]+x*y)%P
    return c

def ev(a,x):
    v=0
    for y in reversed(a): v=(v*x+y)%P
    return v

def bm(s):
    # C(z)=1+c1*z+...+cL*z^L; recurrence sum C[i]s[t-i]=0.
    C=[1]; B=[1]; L=0; m=1; b=1
    for t in range(len(s)):
        delta=(s[t]+sum(C[i]*s[t-i] for i in range(1,L+1)))%P
        if not delta: m+=1; continue
        T=C[:]; a=delta*inv(b)%P
        if len(C)<len(B)+m: C += [0]*(len(B)+m-len(C))
        for i,v in enumerate(B): C[i+m]=(C[i+m]-a*v)%P
        if 2*L<=t: L=t+1-L; B=T; b=delta; m=1
        else: m+=1
        C += [0]*max(0,L+1-len(C))
    return list(reversed(C[:L+1]))

def decode_moments(s, nodes, erase):
    g=[1]
    for j in erase: g=conv(g,[-nodes[j]%P,1])
    z=[sum(v*s[k+i] for i,v in enumerate(g))%P for k in range(len(s)-len(erase))]
    loc=bm(z)
    support=[j for j in nodes if j not in erase and ev(loc,nodes[j])==0]
    assert len(support)==len(loc)-1
    J=sorted(set(erase)|set(support))
    # Lagrange inversion (naive construction of each quotient here).
    Q=[1]
    for j in J: Q=conv(Q,[-nodes[j]%P,1])
    out={}
    for j in J:
        x=nodes[j]; a=[0]*len(J); a[-1]=Q[-1]
        for i in range(len(a)-2,-1,-1): a[i]=(Q[i+1]+x*a[i+1])%P
        out[j]=sum(v*s[i] for i,v in enumerate(a))*inv(ev(a,x))%P
    assert all(sum(v*pow(nodes[j],k,P) for j,v in out.items())%P==s[k] for k in range(len(s)))
    return out,support

def syndrome(E,q):
    n=len(E); z=[pow(2,j,P) for j in range(n)]
    assert len(set(z))==n
    return [[sum(E[d-j][j]*pow(z[j],k,P) for j in range(max(0,d-n+1),min(n-1,d)+1))%P for k in range(q)] for d in range(2*n-1)]

def decode(S,n,r):
    q=2*r; z=[pow(2,j,P) for j in range(n)]
    W=[[pow(x,k,P) for k in range(q)] for x in z]
    interior=[[0]*q for _ in range(2*n-1)]
    piv=[]; rows={}; cols={}
    def push(p,d,u,v):
        a,b,pval,U,V=p; t=d-a-b
        assert t==len(U)==len(V)
        U.append(u); V.append(v)
        L=1
        while L<=t:
            if (t+1)%L==0:
                start=t+1-L
                if start>=L:
                    pairs=[(L,start)] if start==L else [(L,start),(start,L)]
                    for i,j in pairs:
                        for k in range(q):
                            aa=U[i:i+L]
                            bb=[V[h]*W[b+h][k]%P if b+h<n else 0 for h in range(j,j+L)]
                            for h,val in enumerate(conv(aa,bb)):
                                target=a+b+i+j+h
                                assert target>d
                                if target<len(interior): interior[target][k]=(interior[target][k]+val)%P
            L*=2
    for d,sd in enumerate(S):
        nodes={j:z[j] for j in range(max(0,d-n+1),min(n-1,d)+1)}
        erase={j for j in nodes if d-j in rows or j in cols}
        k=len(piv); assert len(erase)<=2*k
        s=[(x-y)%P for x,y in zip(sd,interior[d])]
        vals,support=decode_moments(s,nodes,erase)
        assert len(support)<=r-k
        def owner(i,j): return min(rows.get(i,n),cols.get(j,n))
        for h,p in enumerate(piv):
            a,b,pval,U,V=p
            i=d-b; j=d-a
            u=vals.get(b,0) if i<n and owner(i,b)==h else 0
            v=vals.get(j,0)*inv(pval)%P if j<n and owner(a,j)==h else 0
            push(p,d,u,v)
        for j in sorted(support):
            a=d-j; b=j; val=vals[j]
            assert val and a not in rows and b not in cols
            rows[a]=cols[b]=len(piv); piv.append((a,b,val,[val],[1]))
    E=[[0]*n for _ in range(n)]
    for a,b,pval,U,V in piv:
        for i in range(a,n):
            for j in range(b,n): E[i][j]=(E[i][j]+U[i-a]*V[j-b])%P
    return E,len(piv)

def matmul(A,B):
    return [[sum(a*b for a,b in zip(row,col))%P for col in zip(*B)] for row in A]

def rank(A):
    A=[row[:] for row in A]; k=0
    for j in range(len(A[0])):
        h=next((h for h in range(k,len(A)) if A[h][j]),None)
        if h is None: continue
        A[k],A[h]=A[h],A[k]; v=inv(A[k][j]); A[k]=[x*v%P for x in A[k]]
        for h in range(k+1,len(A)):
            v=A[h][j]; A[h]=[(x-v*y)%P for x,y in zip(A[h],A[k])]
        k+=1
        if k==len(A):break
    return k

def main():
    rng=random.Random(20261202); count=0; ranks={}
    def check(E,r):
        nonlocal count
        n=len(E); S=syndrome(E,2*r); D,k=decode(S,n,r)
        assert D==E and k==rank(E)
        count+=1; ranks[str(k)]=ranks.get(str(k),0)+1
    # Exhaustive binary factor pairs for n=3 and r=1,2, including degeneracy.
    for n,r in [(3,1),(2,2)]:
        for u in itertools.product(range(2),repeat=n*r):
            A=[u[i*r:(i+1)*r] for i in range(n)]
            for v in itertools.product(range(2),repeat=n*r):
                B=[v[i*n:(i+1)*n] for i in range(r)]
                check(matmul(A,B),r)
    for n in range(2,15):
        for r in range(1,min(n,5)+1):
            for _ in range(8):
                k=rng.randrange(1,r+1)
                A=[[rng.choice([0,0,0,1,-1,2,-2])%P for _ in range(k)] for _ in range(n)]
                B=[[rng.choice([0,0,0,1,-1,2,-2])%P for _ in range(n)] for _ in range(k)]
                check(matmul(A,B),r)
            # anti-diagonal pivots with identical degree, then boundary zeros.
            E=[[0]*n for _ in range(n)]
            for i in range(r): E[i][n-1-i]=i+1
            check(E,r)
    result={'field_modulus':P,'seed':20261202,'successful_cases':count,'observed_ranks':ranks,'scope':'Exact reference decoder, naive convolution and root evaluation; not asymptotic benchmarking.'}
    print(json.dumps(result,indent=2))
if __name__=='__main__': main()
