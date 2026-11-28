"""Five copies, p=5, F=exp((X^5Y+XY^5)/5), and scales (1,i,0,0,0).
The second nonconstant copy supplies the inverse exponential since i^6=-1.
"""
from fractions import Fraction
from math import comb, factorial
def valuation(n):
    if n==0: return float("inf")
    n=abs(n); result=0
    while n%5==0:
        n//=5; result+=1
    return result
def val(x):
    return valuation(x.numerator)-valuation(x.denominator)
def coeff(s,t):
    return Fraction(1,5**(s+t)*factorial(s)*factorial(t))
def check(j,k):
    terms=Fraction()
    witness=False
    bound=-j-k-valuation(factorial(k)*factorial(j))
    for s in range(j+1):
        for t in range(k+1):
            x,y=5*s+t,s+5*t
            if x<k or y<j: continue
            raw=coeff(s,t)*coeff(j-s,k-t)
            terms+=(-1)**(j+k-s-t)*comb(x,k)*comb(y,j)*raw
            witness|=val(raw)<=bound
    normalized=terms*5**(j+k)*factorial(j)*factorial(k)
    assert val(normalized)==0 and (normalized.numerator-normalized.denominator)%5==0
    assert witness
if __name__=="__main__":
    for j in range(7):
        for k in range(7): check(j,k)
    print("All 49 multiplicity pairs passed, including orders divisible by 5.")
