"""Exact cyclotomic orbit certificates for the literal Dirichlet polynomial packet."""
from functools import lru_cache
from math import gcd, isqrt

def require(condition, message):
    if not condition:
        raise ValueError(message)

def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return tuple(a)

def monic(p, d, a):
    digits = []
    for _ in range(d):
        a, b = divmod(a, p)
        digits.append(b)
    return tuple(digits) + (1,)

def product_poly(a, b, p):
    if not a or not b:
        return ()
    coeff = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            coeff[i+j] = (coeff[i+j] + x*y) % p
    return trim(coeff)

def divide(a, b, p):
    require(b and b[-1] == 1, 'a monic divisor is required')
    r = list(a)
    q = [0] * max(0, len(a) - len(b) + 1)
    while len(r) >= len(b):
        t, c = len(r)-len(b), r[-1]
        q[t] = c
        for j,y in enumerate(b):
            r[t+j] = (r[t+j]-c*y) % p
        r = list(trim(r))
    return trim(q), tuple(r)

def divisors(s):
    return [d for d in range(1,s+1) if s % d == 0]

def prime(p):
    return p >= 2 and all(p % j for j in range(2,isqrt(p)+1))

def x_power_minus_one(s,p):
    return (p-1,) + (0,)*(s-1) + (1,)

@lru_cache(maxsize=None)
def phi_poly(s,p):
    a = x_power_minus_one(s,p)
    for d in divisors(s)[:-1]:
        a,r = divide(a,phi_poly(d,p),p)
        require(not r, 'cyclotomic polynomial division')
    return a

def order(p,s):
    a = 1 % s
    for j in range(1,s+1):
        a = p*a % s
        if a == 1 % s:
            return j
    raise ValueError('nonunit in multiplicative order')

def prime_to_part(m,p):
    while m % p == 0:
        m //= p
    return m

def irreducible(f,p):
    return all(divide(f,monic(p,e,a),p)[1] for e in range(1,(len(f)-1)//2+1)
               for a in range(p**e))

def add(a,b,p):
    return trim([((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%p
                 for i in range(max(len(a),len(b)))])

def certificate(m,p):
    require(m>=1 and prime(p), 'modulus parameters')
    s=prime_to_part(m,p)
    h=order(p,s)
    phi=phi_poly(s,p)
    f=next(monic(p,h,i) for i in range(p**h) if not divide(phi,monic(p,h,i),p)[1])
    require(irreducible(f,p), 'field presentation')
    def multiply(a,b):
        return divide(product_poly(a,b,p),f,p)[1]
    zeta=divide((0,1),f,p)[1]
    roots=[(1,)]
    for _ in range(1,s):
        roots.append(multiply(roots[-1],zeta))
    require(len(set(roots))==s and multiply(roots[-1],zeta)==(1,), 'exact order')
    visited=set()
    labels=[]
    for i in range(s):
        if i in visited:
            continue
        orbit=[]
        j=i
        while j not in visited:
            orbit.append(j)
            visited.add(j)
            j=j*p%s
        require(j==i,'orbit does not close')
        poly=[(1,)]
        for j in orbit:
            nxt=[()]*(len(poly)+1)
            neg=trim([(-x)%p for x in roots[j]])
            for u,c in enumerate(poly):
                nxt[u]=add(nxt[u],multiply(c,neg),p)
                nxt[u+1]=add(nxt[u+1],c,p)
            poly=nxt
        require(all(len(c)<=1 for c in poly),'Frobenius descent')
        label=tuple(c[0] if c else 0 for c in poly)
        require(label[-1]==1 and len(label)==1+len(orbit),'wrong monic degree')
        labels.append(label)
    require(len(set(labels))==len(labels), 'duplicate label')
    total=(1,)
    for g in labels:
        total=product_poly(total,g,p)
    require(total==x_power_minus_one(s,p),'incomplete factorization')
    profile={e:sum(len(g)==e+1 for g in labels) for e in sorted({len(g)-1 for g in labels})}
    return s,h,f,set(labels),profile

# The following two routines deliberately use the quotient-word quantifier from
# PolynomialCode.lean rather than the division used by the orbit constructor.
@lru_cache(maxsize=None)
def packet_divides(p,f,a):
    d=len(a)-len(f)
    return d>=0 and any(product_poly(f,monic(p,d,b),p)==a for b in range(p**d))

def packet_labels(m,p):
    F=x_power_minus_one(m,p)
    labels=set()
    for e in range(1,m+1):
        for a in range(p**e):
            f=monic(p,e,a)
            if packet_divides(p,f,F) and all(not packet_divides(p,monic(p,t,b),f)
                      for t in range(1,e) for b in range(p**t)):
                labels.add(f)
    return labels

def main():
    small=[(m,p) for p in (2,3,5,7) for m in range(1,8) if p**m<=128]
    larger=[(21,2),(84,2),(28,3),(45,2),(65,2),(91,2),(26,3),(31,5),(248,2),(63,2)]
    for m,p in small+larger:
        s,h,f,labels,profile=certificate(m,p)
        if (m,p) in small:
            require(packet_labels(m,p)==labels,'disagreement with literal masks')
        for k in list(range(1,2*h+1))+[1234567]:
            got=sum(e*n for e,n in profile.items() if k%e==0)
            require(got==gcd(m,(pow(p,k,m)-1)%m),'fixed-point count')
        if (m,p) in larger:
            print(f'p={p} m={m} p-free={s} splitting degree={h} degree:count={profile}')
    print(f'{len(small)} complete literal factor scans; {len(larger)} additional orbit certificates; all passed.')

if __name__=='__main__':
    main()
