# Monsky rank s(n) for n with at most two odd prime factors, by residue/Legendre class.
import cypari2, sys
pari=cypari2.Pari()
src=open(__file__.replace('table2.py','cong_check.py')).read()
exec(src.split("N=int(sys.argv[1])")[0].split("pari.default(\"realprecision\", 38)")[1])
primes=[int(p) for p in pari.primes(400) if p>2]
T={}
for mult in (1,2):
    for p in primes:
        T.setdefault((mult,p%8),set()).add(monsky(mult*p))
    for i,p in enumerate(primes):
        for q in primes[i+1:]:
            a,b=sorted([(p%8,p),(q%8,q)])
            key=(mult,a[0],b[0],legendre(a[1],b[1]))
            T.setdefault(key,set()).add(monsky(mult*p*q))
for k in sorted(T,key=lambda k:(len(k),k)):
    assert len(T[k])==1 or (len(k)==4 and k[1]==k[2]),(k,T[k])
    print(k,sorted(T[k]))
