# Numerical check of the classical inputs for all m <= M with 4 !| m, m != 7 mod 8:
#  (G1) R_3(m) = 12 h(-4m) (m = 1,2 mod 4, m > 1),  R_3(m) = 24 h(-m) (m = 3 mod 8, m > 3)
#  (G2) number of genera = |C/C^2|: 2^t for D=-4m (m = 1,2 mod 4), 2^(t-1) for D=-m (m = 3 mod 8)
#  (B)  primitive representations with a zero coordinate <= 12*2^t; with two coordinates equal up to sign <= 12*2^t
#  (K)  if |C^2| >= 3 (resp. >= 2 for m = 3 mod 8) then m is a sum of three distinct positive squares
import cypari2, math, sys
pari=cypari2.Pari(); M=int(sys.argv[1]); bad=0; n=0
for m in range(2,M+1):
    if m%4==0 or m%8==7: continue
    R=zero=eq=good=0; s=math.isqrt(m)
    for x in range(-s,s+1):
        for y in range(-s,s+1):
            r=m-x*x-y*y
            if r<0: continue
            z=math.isqrt(r)
            if z*z!=r: continue
            for zz in ({z,-z}):
                if math.gcd(math.gcd(x,y),zz)!=1: continue
                R+=1
                if x*y*zz==0: zero+=1
                a=sorted((abs(x),abs(y),abs(zz)))
                if a[0]==a[1] or a[1]==a[2]: eq+=1
                if a[0]>0 and a[0]<a[1]<a[2]: good+=1
    t=len([p for p in pari.factor(m)[0] if int(p)!=2])
    D=-4*m if m%4 in (1,2) else -m
    h,cyc=pari.quadclassunit(D)[0:2]; h=int(h); cyc=[int(c) for c in cyc]
    rank2=sum(1 for c in cyc if c%2==0); sq=h>>rank2
    expR=12*h if m%4 in (1,2) else (24*h if m>3 else 8)
    gen=t if m%4 in (1,2) else t-1
    ok = (R==expR) and rank2==gen and zero<=12*2**t and eq<=12*2**t
    need=3 if m%4 in (1,2) else 2
    if sq>=need and good==0: ok=False
    if not ok: bad+=1; print("FAIL",m,R,expR,rank2,gen,zero,eq,sq,good)
    n+=1
print("checked",n,"values of m <=",M,"; failures:",bad)
