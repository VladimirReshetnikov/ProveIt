"""Exact checks for the finite Selberg quadratic form and the conductor restriction."""
from fractions import Fraction as F
from math import gcd,isqrt,lcm,prod

def phi(n):
    return sum(gcd(j,n)==1 for j in range(1,n+1))

def mu(n):
    if n==1: return 1
    d=next(d for d in range(2,n+1) if n%d==0)
    return 0 if (n//d)%d==0 else -mu(n//d)

def sieve(d,z,K):
    ds=[r for r in range(1,z+1) if gcd(r,d)==1 and mu(r)]
    G=sum(F(1,phi(r)) for r in ds)
    weights={r:r*sum(F(mu(h//r)*mu(h),phi(h)) for h in ds if h%r==0)/G for r in ds}
    assert weights[1]==1 and all(abs(v)<=1 for v in weights.values())
    assert sum(weights[r]*weights[s]/lcm(r,s) for r in ds for s in ds)==1/G
    harmonic=sum(F(1,j) for j in range(1,z+1))
    assert G*d>=phi(d)*harmonic
    actual=sum(sum(weights[r] for r in ds if (1+d*j)%r==0)**2 for j in range(1,K+1))
    assert actual<=K/G+z*z
    return len(ds)

def main():
    assert sum(F(1,16+i) for i in range(1,17))>F(2,3)
    assert all(sum(F(1,i) for i in range(1,2**s+1))>=F(2*(s+1),3) for s in range(5))
    assert all((k+1)**4<=3**4*2**k for k in range(8))
    cases=[(d,z,K) for d in (1,2,3,12,30,41) for z in (1,2,4,8,16,24) for K in (3,31,273)]
    for d,z,k in cases:sieve(d,z,k)
    m,y=101,2**90
    L=(2*y).bit_length()
    tau=2
    price=4000*(m+1)**4*L**2
    exact=18*(2*y)*tau+m*isqrt(2*y)*L
    old=(2*y-1)*tau*L+m*isqrt(2*y)*L+2
    T=isqrt(y*price**2)
    assert exact<=T<old and tau*tau*y<=(111*(m+1)**4*L*L)**2
    print(f'{len(cases)} finite Selberg forms and error bounds passed.')
    print(f'm={m} y=2^90 L={L} new={exact} allowed={T} old={old}')
    # Exact boundary of the dyadic window for an arbitrary positive-product pair.
    for y in range(1,64):
        for A in range(1,5):
            T=isqrt(y*A*A)
            for Y in range(1,160):
                k=2*(Y.bit_length()-1)
                lo=1<<max(0,k-T); hi=1<<(k+T+1)
                for X in {1,max(1,lo-1),lo,hi-1,hi}:
                    assert (lo<=X<hi)==((X.bit_length()-1-k)**2<=y*A*A)
    print('Both exact binary endpoints and the saturated lower endpoint passed.')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Use Python without -O')
    main()
