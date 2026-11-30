"""Exact Pluecker, content, and local distortion checks over the rationals."""
from fractions import Fraction as F
from itertools import combinations
from functools import reduce
from math import gcd, lcm

def wedge2(rows):
    return [a*d-b*c for (a,b),(c,d) in combinations(rows,2)]

def valuation(x,p):
    assert x
    x=F(x)
    def multiplicity(n):
        result=0
        while n%p==0:
            n//=p
            result+=1
        return result
    return multiplicity(abs(x.numerator))-multiplicity(x.denominator)

def content(values):
    den=lcm(*(F(v).denominator for v in values))
    return F(reduce(gcd,(int(v*den) for v in values)),den)

def nu(v,p):
    return min(valuation(x,p) for x in v if x)

def main():
    Y=[(F(2),F(0)),(F(2),F(3)),(F(4),F(15))]
    P=wedge2(Y)
    assert P==[6,30,18] and content(P)==6
    # The exterior map contains cancellation: row 3 -> row 3 - 5 row 2.
    Yt=[Y[0],Y[1],tuple(x-5*y for x,y in zip(Y[2],Y[1]))]
    P1=wedge2(Yt)
    assert P1==[6,0,18] and nu(P1,3)==nu(P,3)
    # A local rational coordinate change normalizes the content at 2.
    Y2=[tuple(x/2 for x in Yt[0]),Yt[1],Yt[2]]
    P2=wedge2(Y2)
    assert P2==[3,0,18] and nu(P2,2)-nu(P,2)==-1
    # a_2=0, d_2=-1; a_3=1, d_3=0; direct integrality elsewhere.
    B=sum((x/content(P))**2 for x in P)
    realgram=sum(x*x for x in P)
    assert B==35 and realgram==6**2*35
    a,b,c=(sum(t[0]**2 for t in Y),sum(t[0]*t[1] for t in Y),sum(t[1]**2 for t in Y))
    assert realgram==a*c-b*b
    for a in range(1,8):
        for b in range(-8,9):
            scaled=F(2)**(-a)
            assert valuation(scaled,2)==-a
            assert valuation(scaled*F(2)**b,2)==b-a
    print('Passed short-span checks. Minors 6,30,18; content 6; squared Gram volume 1260.')

if __name__=='__main__':
    main()
