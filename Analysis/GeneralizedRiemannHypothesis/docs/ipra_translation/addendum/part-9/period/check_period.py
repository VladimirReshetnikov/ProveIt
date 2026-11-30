"""Exact checks of graph coordinates, torus projection and radial masses."""
from fractions import Fraction as F
from math import comb, factorial


def multiply(p, q):
    """Cyclic convolution over Q in Q[z]/(z**L-1)."""
    r = [F(0)] * len(p)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[(i+j) % len(p)] += x*y
    return r


def poly_power(p, n):
    r = [F(1)] + [F(0)]*(len(p)-1)
    while n:
        if n % 2:
            r = multiply(r,p)
        p = multiply(p,p)
        n //= 2
    return r


def moment_checks():
    for n in range(2,13):
        for m in range(13):
            D = n+m-1
            c = (n-1)*comb(D,m)
            assert c*factorial(m)*factorial(n-2) == factorial(D)
            for z in (F(0),F(1,9),F(1,2),F(9,10),F(1)):
                survival = sum(comb(D,j)*z**j*(1-z)**(D-j) for j in range(m+1))
                lower_mass = c*sum((-1)**j*comb(n-2,j)*z**(m+j+1)/
                                   (m+j+1) for j in range(n-1))
                assert survival == 1-lower_mass
            N = n+m
            h = F(comb(D,m)*n**n*m**m, N**N)
            assert h >= F(n,N*(N+1))
    print('715 exact survival comparisons and 143 normalization and stationary checks')


def fourier_checks():
    L=24
    beta=F(1,5)
    inv=[(1-beta)*beta**j/(1-beta**L) for j in range(L)]
    for n in (2,3,6):
        # Exact finite Haar average over the L-th roots of unity.
        row=poly_power(inv,n)
        assert sum(row)==1
        for m in (-2,-1,0,1,2,5):
            target=F(0) if m<0 else (1-beta)**n*comb(n+m-1,m)*beta**m
            first=m%L if m<0 else m+L
            # Included aliases are a subseries of the full upper tail. Neighboring
            # masses have ratio beta*(k+n)/(k+1), decreasing for n>1.
            first_mass=(1-beta)**n*comb(n+first-1,first)*beta**first
            ratio=beta*F(first+n,first+1)
            assert ratio<1 and 0<=row[m%L]-target<=first_mass/(1-ratio)
    n,m=8002,3
    N=n+m
    h=F(comb(N-1,m)*n**n*m**m,N**N)
    assert F(223,1000)<h<F(225,1000)
    print('18 positive/annihilated Fourier modes checked by exact cyclic rational arithmetic')
    print('doubled parameter (8001,-8001), compact weight 4004: 223/1000 < period < 225/1000')


def mm(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def graph_checks():
    # rho=k=1, basis (e,x,z,e*). Real a and frame parameter v, b=0.
    J=[[0,0,0,1],[0,1,0,0],[0,0,-1,0],[1,0,0,0]]
    for a,v in ((F(2),F(3)),(F(-1,2),F(8,3)),(F(7,5),F(-2))):
        U=[[1,a,0,-a*a/2],[0,1,0,-a],[0,0,1,0],[0,0,0,1]]
        L=[[1,0,v,v*v/2],[0,1,0,0],[0,0,1,v],[0,0,0,1]]
        u=mm(U,L)
        assert mm(mm(list(zip(*u)),J),u)==J
        assert u[0][2]==v
        recovered=mm(u,mm(mm(J,list(zip(*L))),J))
        assert recovered==U and recovered[0][1]==a
    print('3 nontrivial rational unipotent products and inverse coordinate checks')


if __name__=='__main__':
    moment_checks()
    fourier_checks()
    graph_checks()
