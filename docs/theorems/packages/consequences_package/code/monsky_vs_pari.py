# Compare s(n) from Monsky's matrix with the 2-Selmer rank reported by PARI's ellrank
# (upper rank bound + 2-rank bound for Sha), for squarefree n <= N.  Requires cypari2.
import sys, math, cypari2
pari=cypari2.Pari(); pari.allocatemem(10**9)
src=open(__file__.replace('monsky_vs_pari.py','cong_check.py')).read()
exec(src.split("N=int(sys.argv[1])")[0].split("pari.default(\"realprecision\", 38)")[1])
N=int(sys.argv[1]) if len(sys.argv)>1 else 3000
bad=cnt=0
for n in range(1,N+1):
    if not squarefree(n): continue
    rk=pari.ellrank(pari.ellinit([0,0,0,-n*n,0])); cnt+=1
    if int(rk[1])+int(rk[2])!=monsky(n): bad+=1; print("mismatch",n)
print("checked",cnt,"squarefree n <=",N,"; mismatches:",bad)
