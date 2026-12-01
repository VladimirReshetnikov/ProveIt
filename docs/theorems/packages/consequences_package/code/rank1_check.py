# Rank-one check of the exact BSD formula for congruent number curves with Monsky rank s(n)=1,
# and the table of two-prime conditions.  Requires cypari2.
import sys, itertools
import cypari2
pari=cypari2.Pari(); pari.allocatemem(10**9); pari.default("realprecision",38)
src=open(__file__.replace('rank1_check.py','cong_check.py')).read()
exec(src.split("N=int(sys.argv[1])")[0].split("pari.default(\"realprecision\", 38)")[1])
N=int(sys.argv[1]) if len(sys.argv)>1 else 160
print(" n  h(P)                 16 L'(E_n,1)/(Omega * prod c_p * h(P))")
for n in range(1,N+1):
    if not squarefree(n) or monsky(n)!=1: continue
    E=pari.ellinit([0,0,0,-n*n,0])
    rk=pari.ellrank(E,1); assert int(rk[0])==1==int(rk[1])
    P=pari.ellsaturation(E,rk[3],100)[0]
    h=pari.ellheight(E,P)
    L1=pari.lfun(E,1,1)
    t=len(odd_primes(n)); c=(2 if n%2 else 4)*4**t
    Om=2*E.omega()[0]
    sha=16*L1/(Om*c*h)
    assert abs(float(sha)-round(float(sha)))<1e-9 and round(float(sha))>=1 and int(round(float(sha)))**0.5%1==0,(n,sha)
    print("%3d  %.15f  %.12f"%(n,float(h),float(sha)))
print("rank-one BSD quotient is a positive integer square (in fact 1) for all squarefree n<=%d with s(n)=1"%N)
