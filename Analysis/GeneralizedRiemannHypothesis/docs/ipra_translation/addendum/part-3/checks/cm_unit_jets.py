"""CM quotient-discriminant and divided-power jet checks.

The default checks use only the Python standard library. --numeric additionally
compares the two class-number-three area formulas using mpmath.
"""
import argparse
from fractions import Fraction
from math import comb, factorial


def theta_jet(order, quadratic, linear, constant):
    """Derivatives at zero for b'' = 6 b² + linear*b + constant,
    (log theta)'' = quadratic - b, with b(0) = b'(0) = theta'(0) = 0."""
    b = [0] * (order + 1)
    for n in range(order - 1):
        b[n + 2] = (6 * sum(comb(n, i) * b[i] * b[n-i] for i in range(n+1))
                    + linear * b[n] + (constant if n == 0 else 0))
    cumulants = [0] + [0 if n == 1 else quadratic if n == 2 else -b[n-2]
                       for n in range(1, order+1)]
    derivatives = [1]
    for n in range(order):
        derivatives.append(sum(comb(n, i)*cumulants[i+1]*derivatives[n-i]
                               for i in range(n+1)))
    return derivatives


def convolution(a, b):
    return [sum(a[j] * b[n-j] for j in range(n+1)) for n in range(len(a))]


def check_seven(order=28):
    # Unscaled short curve (good normalized coordinates follow by Z -> 112^(1/4) Z).
    # Arithmetic in Q[omega]/(omega^2-omega+2) is represented by rational pairs.
    deriv = theta_jet(order, quadratic=-8, linear=84, constant=224)
    theta = [Fraction(value, factorial(j)) for j, value in enumerate(deriv)]
    assert all(deriv[j] == 0 for j in range(1, order+1, 2))
    assert all(deriv[2*j] % 4**j == 0 for j in range(order//2 + 1))
    assert deriv[:7] == [1, 0, -8, 0, -32, 0, 384]

    def add(x, y):
        return (x[0]+y[0], x[1]+y[1])

    def mul(x, y):
        return (x[0]*y[0]-2*x[1]*y[1], x[0]*y[1]+x[1]*y[0]+x[1]*y[1])

    def scale(k, x):
        return (k*x[0], k*x[1])

    def one_minus(f, t):
        out = [scale(-v,t) for v in f]
        out[0] = add(out[0], (1,0))
        return out

    def conv_field(x, y):
        out = []
        for n in range(len(x)):
            a = (0, 0)
            for i in range(n+1):
                a = add(a, mul(x[i],y[n-i]))
            out.append(a)
        return out

    # z = 1/x solves a separate ODE on y²=x³-35x-98 at the identity.
    z = [Fraction(0)]*(order+1)
    for n in range(order-1):
        zz = convolution(z[:n+1], z[:n+1])
        zzz = convolution(zz, z[:n+1])
        z[n+2] = ((2 if n == 0 else 0)-210*zz[n]-784*zzz[n])/((n+2)*(n+1))

    omega = (0,1)
    alpha2 = mul(omega,omega)
    s = (-4,1)
    B = add(scale(3,mul(s,s)), (-35,0))
    # Sum of x(Q)-7 over [omega]Q=T from the roots of the quadratic
    # (x-7*omega²)(x-s)+B, with multiplicities.
    trace = add(add(scale(7,alpha2),s),(-14,0))
    trace_bar = (trace[0]+trace[1],-trace[1])
    assert add(trace_bar,scale(-1,trace)) == scale(-8,(-1,2))

    numerator = conv_field(one_minus(z,scale(7,alpha2)),one_minus(z,s))
    numerator = [add(n,scale(zz,B)) for n,zz in zip(numerator,convolution(z,z))]
    denominator = conv_field(one_minus(z,(7,0)),one_minus(z,(7,0)))
    # Full isogeny pullback identity through the chosen order.
    theta_omega, omega_pow = [], (1,0)
    for t in theta:
        theta_omega.append(scale(t,omega_pow))
        omega_pow = mul(omega_pow,omega)
    left = conv_field(conv_field(theta_omega,theta_omega),denominator)
    t2 = convolution(theta,theta)
    t4 = convolution(t2,t2)
    right = conv_field([(v,0) for v in t4],numerator)
    assert left == right
    print(f"d=7: fibre trace, divisibility, and pullback identity through order {order}")


def check_twenty_three():
    # P = -D². Evaluate P³-1222 P²+727653 P+1 and reduce by
    # D³-22 D²+853 D+1. This is exact integer arithmetic.
    f = [1,0,-727653,0,-1222,0,-1]
    cubic = [1,853,-22,1]
    for degree in range(6,2,-1):
        lead = f[degree]
        for i in range(4):
            f[degree-3+i] -= lead*cubic[i]
    assert not any(f)
    print("d=23: resultant unit polynomial for P = u^36 verified")


def numerical_area():
    import mpmath as mp
    mp.mp.dps = 35
    d = 23
    omega = (1+mp.j*mp.sqrt(d))/2
    Delta = mp.findroot(lambda x: x**3-22*x**2+853*x+1, -1/mp.mpf(853))

    def discriminant(v,tau):
        q = mp.exp(2*mp.pi*mp.j*tau)
        eta_product = mp.fprod(1-q**n for n in range(1,101))
        return (2*mp.pi/v)**12*q*eta_product**24

    # I = p²/2, basis 2 and c. Replacing the basis by c and -2-c reduces it.
    c = (omega-2)/2
    disc0 = discriminant(1,omega)
    disc1 = discriminant(c,-2/c-1)
    P = Delta**3 * abs(disc1/disc0)**2
    assert abs(P/(-Delta**2)-1) < mp.mpf('1e-30')
    chi = [0]+[1 if pow(a,11,d) == 1 else -1 for a in range(1,d)]
    # Constant and linear terms of q^(-s) sum chi(a) zeta(s,a/q).
    L = -sum(chi[a]*mp.digamma(mp.mpf(a)/d) for a in range(1,d))/d
    Lprime = (-sum(chi[a]*mp.stieltjes(1,mp.mpf(a)/d) for a in range(1,d))/d
              - mp.log(d)*L)
    lhs = omega.imag*(abs(disc0/Delta))**(mp.mpf(1)/6)*abs(P)**(mp.mpf(1)/18)
    rhs = 2*mp.pi**2/mp.sqrt(d)*mp.exp(mp.euler-Lprime/L)
    assert abs(lhs-rhs) < mp.mpf('1e-30')
    print("d=23: eta-product and logarithmic-derivative areas", mp.nstr(lhs,24))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--numeric", action="store_true")
    args = parser.parse_args()
    check_seven()
    check_twenty_three()
    if args.numeric:
        numerical_area()
