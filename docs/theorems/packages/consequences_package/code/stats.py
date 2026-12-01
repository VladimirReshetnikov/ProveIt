# Empirical statistics for squarefree n: Monsky's 2-Selmer rank s(n) by residue class,
# and vanishing of Tunnell's number.  Requires cypari2.
import sys, math, cypari2
pari=cypari2.Pari(); pari.allocatemem(10**9)
src=open(__file__.replace('stats.py','cong_check.py')).read()
exec(src.split("N=int(sys.argv[1])")[0].split("pari.default(\"realprecision\", 38)")[1])
N=int(sys.argv[1]) if len(sys.argv)>1 else 200000
M=int(sys.argv[2]) if len(sys.argv)>2 else 4000
lam=1.0
for k in range(1,200): lam/= (1+2.0**-k)
d=[lam]; 
for r in range(1,8): d.append(d[-1]*2/(2**r-1))
print("Heath-Brown constants d_r, r=0..5:",["%.5f"%x for x in d[:6]])
cnt={}
for n in range(1,N+1):
    if n%4==0 or not squarefree(n): continue
    key=("odd" if n%2 else "even", n%8 in (5,6,7))
    s=monsky(n); cnt.setdefault(key,{}); cnt[key][s]=cnt[key].get(s,0)+1
for key in sorted(cnt):
    tot=sum(cnt[key].values())
    print("squarefree n<=%d, %s, n mod 8 in {5,6,7}: %s  total %d :"%(N,key[0],key[1],tot),
          {s:"%.4f"%(c/tot) for s,c in sorted(cnt[key].items())})
z=[0,0];tot=[0,0];bigsha={}
for n in range(1,M+1):
    if not squarefree(n): continue
    c=n%8 in (5,6,7); tot[c]+=1
    a,_=tunnell(n)
    if a==0: z[c]+=1
    else:
        k=abs(a)>>len(odd_primes(n)); bigsha[k*k]=bigsha.get(k*k,0)+1
print("squarefree n<=%d: classes 1,2,3 mod 8: %d of %d have Tunnell number 0 (rank>=2 expected); classes 5,6,7: %d of %d"%(M,z[0],tot[0],z[1],tot[1]))
print("orders of Sha(E_n) (n<=%d, L(E_n,1)!=0), value:count ->"%M, dict(sorted(bigsha.items())))
