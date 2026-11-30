"""Replays and independent scalar fixtures; run with Python 3.10+."""
from fractions import Fraction as F
from haar_coeff import (Coefficient, G, Haar, PONE, conj, det, mul, power)

def abs2(p):
    return mul(p,conj(p))

def run():
    u=Haar([1,1]); k=u.k
    assert u.integrate(abs2(power(k[0][0],2)))==G(F(1,3))
    q=mul(mul(k[0][0],k[1][1]),conj(mul(k[0][1],k[1][0])))
    assert u.integrate(q)==G(F(-1,6))
    assert u.integrate(abs2(det(k)))==G(1)
    u=Haar([1,-1,1])
    assert u.integrate(mul(abs2(u.k[0][2]),abs2(u.k[1][1])))==G(F(1,2))
    u=Haar([1,1,1]); p=PONE
    for i in range(3):
        p=mul(p,u.k[i][i])
    assert u.integrate(abs2(p))==G(F(7,120))
    print("Haar moments 1/3, -1/6, 1, 1/2, 7/120 passed.")
    h=F(5,3); s=F(4,3)
    for p in [1,2,3,7,15]:
        # Includes complex Gaussian-rational phases and a non-diagonal group point.
        for phase in [G(1),G(0,1),G(F(3,5),F(4,5))]:
            g=[[phase*G(h),phase*G(s)],[G(s),G(h)]]
            # Left multiplication by diag(phase,1) contributes phase^p.
            c=Coefficient([1,-1],[2*p-1,1-2*p],g)
            assert c.Q==PONE and c.c0==1
            assert c.approximant(1)==G(h**(-2*p))*phase**p
            assert c.error_bound(1)==0
    print("Fifteen U(1,1) coefficients with independent phase and boost formulas passed.")
    c=Coefficient([1,-1],[8001,-8001],[[h,s],[s,h]])
    assert c.Q==PONE and c.c0==1 and c.approximant(1)==G(F(9,25)**4001)
    print("Large-gap U(1,1), doubled parameter (8001,-8001), passed.")
    g=[[h,0,s],[0,1,0],[s,0,h]]
    c=Coefficient([1,1,-1],[2,-2,0],g)
    assert (c.c0,c.dim,c.den_exp,c.num_exp)==(F(1,3),9,4,3)
    beta=(s/h)**2
    # With t=|u_01|^2 uniform on [0,1], P= h^-3(1-t)^2 and
    # Q=(1-beta*t)^2. Integrate the polynomial approximant independently.
    def integral_poly(a):
        return sum(x*F(2,(i+1)*(i+2)*(i+3)) for i,x in enumerate(a))
    def mul_diff(a):
        b=[F(0)]*(len(a)+2)
        for i,x in enumerate(a):
            b[i+1]+=2*beta*x
            b[i+2]-=beta**2*x
        return b
    term=[F(1)]; approx=F(0)
    for n in range(1,7):
        approx+=3/h**3*integral_poly(term)
        assert c.approximant(n)==G(approx)
        term=mul_diff(term)
    partial=sum(6/h**3*beta**j/((j+2)*(j+3)) for j in range(64))
    tail=6/h**3*beta**64/(66*67*(1-beta))
    for n in (1,3,6):
        lower=c.approximant(n).x
        # Independent sharp lower bound on Q gives a meaningful remainder.
        tight=3/h**3*(1-(1-beta)**2)**n/(1-beta)**2
        assert lower<=partial and partial+tail-lower<=tight<=c.error_bound(n)
    print("Six U(2,1) approximants agree with independent one-variable integration.")
    print("U(2,1) true coefficient in [ %d/10^12 , %d/10^12 ]" %
          (partial*10**12//1, -(-(partial+tail)*10**12//1)))
    try:
        Coefficient([1,-1],[1,-1],[[1,1],[0,1]])
    except ValueError:
        pass
    else:
        raise AssertionError("invalid group input accepted")
    print("Rejection of a matrix outside U(1,1) passed.")

if __name__=="__main__":
    run()
