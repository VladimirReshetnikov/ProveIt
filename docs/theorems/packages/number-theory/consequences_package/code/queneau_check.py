# Checks for the primitive-root section: Queneau numbers, shuffles, all-one polynomials.
def is_prime(m):
    if m<2: return False
    i=2
    while i*i<=m:
        if m%i==0: return False
        i+=1
    return True
def order(a,m):
    k=1; x=a%m
    while x!=1: x=x*a%m; k+=1
    return k
def spiral_is_cycle(n):
    # Queneau--Daniel permutation: sigma(2k)=k, sigma(2k-1)=n+1-k  on {1..n}
    sig={}
    for x in range(1,n+1):
        sig[x]= x//2 if x%2==0 else n-(x-1)//2
    x=1; L=0
    while True:
        x=sig[x]; L+=1
        if x==1: break
    return L==n
N=3000; Q=[]
for n in range(1,N+1):
    brute=spiral_is_cycle(n)
    p=2*n+1
    crit= is_prime(p) and (order(2,p)==2*n or (n%2==1 and order(2,p)==n)) if n>=1 else False
    assert brute==crit,(n,brute,crit)
    if brute: Q.append(n)
print("Queneau numbers <=100:",[q for q in Q if q<=100]); print("count <=",N,":",len(Q))
# in-shuffle of a deck of 2m cards: card in position i (1..2m) goes to 2i mod (2m+1)
for m in range(1,400):
    M=2*m+1
    perm={i:(2*i)%M for i in range(1,2*m+1)}
    x=1;L=0
    while True:
        x=perm[x];L+=1
        if x==1:break
    single=(L==2*m)
    assert single==(is_prime(M) and order(2,M)==2*m)
print("in-shuffle is one 2m-cycle  <=>  2m+1 prime with primitive root 2   (checked m<400)")
# all-one polynomial over F_2: irreducible iff p prime with primitive root 2 (check by trial division over GF(2))
def deg(a): return a.bit_length()-1
def pmod(a,b):
    while a and deg(a)>=deg(b): a^=b<<(deg(a)-deg(b))
    return a
def irreducible(f):
    d=deg(f)
    for g in range(2,1<<(d//2+1)):
        if deg(g)>=1 and pmod(f,g)==0: return False
    return True
for m in range(3,22):
    aop=(1<<m)-1          # 1+x+...+x^{m-1}
    assert irreducible(aop)==(is_prime(m) and order(2,m)==m-1), m
print("AOP of length m irreducible over F_2 <=> m prime with primitive root 2 (checked m<22)")
