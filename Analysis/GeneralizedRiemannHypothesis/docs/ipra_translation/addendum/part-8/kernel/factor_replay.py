"""Replay the literal monic-factor enumeration and carry-free transfers, using only integers."""
from functools import lru_cache
from itertools import product, zip_longest
from math import gcd, isqrt

def strip(row):
    row = list(row)
    while row and row[-1] == 0:
        row.pop()
    return tuple(row)

def plus(a, b, sign=1):
    return strip(x + sign*y for x, y in zip_longest(a, b, fillvalue=0))

def times(a, b):
    if not a or not b:
        return ()
    out = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j] += x*y
    return strip(out)

def scale(a, c):
    return strip(c*x for x in a)

def red(a, p):
    return strip(x % p for x in a)

def divrem(a, b, p):
    assert b
    q = [0]*max(0, len(a)-len(b)+1)
    a = red(a, p)
    for k in reversed(range(len(q))):
        if len(a) == len(b)+k:
            q[k] = a[-1]*pow(b[-1], -1, p) % p
            a = red(plus(a, (0,)*k+scale(b,q[k]), -1), p)
    return strip(q), a

def bezout(g, h, p):
    a,b,u,v,U,V = g,h,(1,),(),(),(1,)
    for _ in range(max(len(g),len(h))+2):
        if not b:
            assert len(a) == 1
            inv = pow(a[0], -1, p)
            return red(scale(u,inv),p), red(scale(v,inv),p)
        q,c = divrem(a,b,p)
        a,b,u,v,U,V = b,c,U,V,red(plus(u,times(q,U),-1),p),red(plus(v,times(q,V),-1),p)
    raise AssertionError("Euclidean step bound")

def pack(a, base):
    out = 0
    for x in reversed(a):
        assert 0 <= x < base
        out = out*base + x
    return out

def digit(x, base, j):
    return x//(base**j) % base

def guard(x,y,c,B,N):
    return all(digit(x,B,j)+c*digit(y,B,j)<B for j in range(N))

def check_product(a,b,B):
    A,Z = pack(a,B),pack(b,B)
    row = times(a,b)
    assert A*Z == pack(row,B)
    # These are the prefix and digit bounds in productGuard for every
    # requested output position. A single horizon covers all lower ones.
    N = len(row)
    assert N*max(a,default=0)*max(b,default=0) < B
    for i in range(N):
        assert guard((A % B**i)*Z,B**i*Z,digit(A,B,i),B,N)
    for j in range(N):
        assert digit(A*Z,B,j) == sum(digit(A,B,i)*digit(Z,B,j-i) for i in range(j+1))
    return A*Z

def transport(g,h,r,w,p,m):
    """g*r = h*w in F_p[X], transport the quotient of h through g."""
    U,V = bezout(g,h,p)
    assert max(map(len,[g,h,r,w,U,V])) <= m+1
    def divided(row):
        assert all(x % p == 0 for x in row)
        return strip(x//p for x in row)
    E = divided(plus(plus(times(U,g),times(V,h)),(1,),-1))
    assert all(x >= 0 for x in E)
    D = divided(plus(times(g,r),times(h,w),-1))
    dp,dm = strip(max(x,0) for x in D),strip(max(-x,0) for x in D)
    B = 1+p+16*(m+1)**2*p**3
    for a,b in [(U,g),(V,h),(g,r),(h,w),(U,w),(V,r),(E,r),(U,dm),(U,dp)]:
        check_product(a,b,B)
    T = plus(times(U,w),times(V,r))
    L = check_product(h,T,B)
    A,Z,pR = pack(times(U,dp),B),pack(plus(times(E,r),times(U,dm)),B),pack(r,B)
    assert pack(U,B)*pack(g,B)+pack(V,B)*pack(h,B) == 1+p*pack(E,B)
    assert pack(g,B)*pack(r,B)+p*pack(dm,B) == pack(h,B)*pack(w,B)+p*pack(dp,B)
    assert L + p*A == pR+p*Z
    N = 3*m+1
    assert guard(L,A,p,B,N) and guard(pR,Z,p,B,N)
    assert L+p*A < B**N and pR+p*Z < B**N
    assert all(digit(L,B,j)%p == digit(pR,B,j)%p for j in range(N))
    # Canonical corrections used by the object rule transferCanonical.
    # Quotient and remainder are taken separately at each B-digit.
    def quot_coeff(row):
        return strip(x//p for x in row)
    agb = plus(times(U,g),times(V,h))
    gy,hw = times(g,r),times(h,w)
    assert red(agb,p)==(1,) and red(gy,p)==red(hw,p)
    new_quotient = red(T,p)
    canonical_left = check_product(h,new_quotient,B)
    pl = check_product(h,quot_coeff(T),B) + check_product(U,quot_coeff(gy),B)
    mi = check_product(quot_coeff(agb),r,B) + check_product(U,quot_coeff(hw),B)
    assert guard(canonical_left,pl,p,B,N) and guard(pR,mi,p,B,N)
    assert canonical_left + p*pl == pR + p*mi
    assert all(digit(canonical_left,B,j)%p==digit(pR,B,j)%p for j in range(N))
    for raw in (agb,gy,hw,T):
        assert pack(raw,B)==pack(red(raw,p),B)+p*pack(quot_coeff(raw),B)
    assert new_quotient and new_quotient[-1] == 1
    assert red(times(h,new_quotient),p) == r
    return new_quotient, bool(dp), bool(dm)

@lru_cache(None)
def words(p,d):
    return tuple(tuple(reversed(c))+(1,) for c in product(range(p),repeat=d))

@lru_cache(None)
def mask(g, f, p):
    if len(g)>len(f):
        return None
    for b in words(p,len(f)-len(g)):
        if red(times(g,b),p)==f:
            return b
    return None

@lru_cache(None)
def irred(g, p):
    return len(g)>1 and all(mask(h,g,p) is None
        for e in range(1,len(g)-1) for h in words(p,e))

def scan(p, k, f):
    assert p >= 2 and all(p%i for i in range(2,isqrt(p)+1)) and k>=1 and f[-1]==1
    d = len(f)-1
    pending = []
    for e in range(1,d+1):
        if k%e == 0:
            for h in words(p,e):
                if irred(h,p) and (q := mask(h,f,p)) is not None:
                    pending.append((h,q))
    charged = pairs = dpos = dneg = 0
    current = f
    while pending:
        (g,r),*later = pending
        assert red(times(g,r),p) == current
        charged += len(g)-1
        assert charged + len(r)-1 == d
        pending = []
        for h,w in later:
            assert red(times(h,w),p) == current and g != h
            q,signp,signm = transport(g,h,r,w,p,d)
            pairs += 1
            dpos += signp
            dneg += signm
            pending.append((h,q))
        current = r
    assert charged<=d
    return charged,pairs,dpos,dneg

def main():
    scans = pairs = dpos = dneg = 0
    for p, max_degree in ((2,5),(3,3),(5,2)):
        for d in range(max_degree+1):
            for f in words(p,d):
                for k in (1,2,3,6):
                    charged,n,a,b = scan(p,k,f)
                    scans+=1; pairs+=n; dpos+=a; dneg+=b
                    if d>0 and f == (p-1,)+(0,)*(d-1)+(1,):
                        assert charged==gcd(d,p**k-1)
    composite = (7,0,1)
    assert sum(mask(g,composite,8) is not None for g in words(8,1))==4
    # Separate stress case with signed defects in both directions. The
    # arbitrary common current has g and h among its distinct factors.
    q = red((4,3,2,1),5)
    g,h = (1,1),(2,1)
    z,_,_ = transport(g,h,red(times(h,q),5),red(times(g,q),5),5,5)
    assert z==q
    assert not guard(9,1,1,10,1) and digit(9+1,10,0)!=digit(9,10,0)+digit(1,10,0)
    print(f"{scans} complete literal scans, {pairs} pairwise transfers")
    print(f"{dpos} transfers with nonzero positive defect, {dneg} with nonzero negative defect")
    print("Checked each packed convolution, prefix guard, balanced product, decoded residue, residual degree and final budget.")
    print("Composite p=8 negative control and an insufficient-base carry both detected.")

if __name__=="__main__":
    main()
