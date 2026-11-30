"""Exact rank-one CM fixture. Fields are written as a+b*w with w^2=-7."""
from fractions import Fraction as F
from math import factorial
from dataclasses import dataclass


@dataclass(frozen=True)
class K:
    a: F = F(0)
    b: F = F(0)

    def __add__(x, y):
        y = field(y)
        return K(x.a + y.a, x.b + y.b)

    __radd__ = __add__

    def __neg__(x):
        return K(-x.a, -x.b)

    def __sub__(x, y):
        return x + (-field(y))

    def __rsub__(x, y):
        return field(y) - x

    def __mul__(x, y):
        y = field(y)
        return K(x.a*y.a - 7*x.b*y.b, x.a*y.b + x.b*y.a)

    __rmul__ = __mul__

    def __truediv__(x, y):
        y = field(y)
        n = y.a*y.a + 7*y.b*y.b
        return x * K(y.a/n, -y.b/n)

    def __pow__(x, n):
        if n < 0:
            return (field(1)/x)**(-n)
        result = field(1)
        for _ in range(n):
            result *= x
        return result


def field(v):
    return v if isinstance(v, K) else K(F(v))


def product(a, b):
    return [sum((a[i]*b[n-i] for i in range(n+1)), field(0))
            for n in range(len(a))]


def exponential(a):
    y = [field(1)]
    for n in range(1, len(a)):
        y.append(sum((i*a[i]*y[n-i] for i in range(1, n+1)), field(0))/n)
    return y


def main(order=18):
    w = K(F(0), F(1))
    alpha = (1+w)/2
    r = (-7+w)/2
    b = 3*r*r-35
    assert r**3-35*r-98 == field(0)
    assert -35-5*b == -35*alpha**4
    assert -98-7*r*b == -98*alpha**6
    assert alpha*(1-w)/2 == field(2)
    # z=1/x in the invariant coordinate, z''=2-210z^2-784z^3.
    z = [field(0)]*(order+1)
    for j in range(order-1):
        zz = product(z,z)
        zzz = product(zz,z)
        z[j+2] = (field(2 if j==0 else 0)-210*zz[j]-784*zzz[j])/((j+2)*(j+1))
    # H=[(1-7 alpha^2 z)(1-r z)+b z^2]/(1-7z)^2.
    def linear(t):
        series = [-t*value for value in z]
        series[0] += 1
        return series

    zz = product(z,z)
    num = [v+b*p for v,p in zip(product(linear(7*alpha**2),linear(r)),zz)]
    den = product(linear(7),linear(7))
    def log_unit(poly):
        base = poly.copy()
        base[0] -= 1
        power = base.copy()
        acc = [field(0)]*(order+1)
        for k in range(1,order+1):
            acc = [a+v*F((-1)**(k+1),k) for a,v in zip(acc,power)]
            power = product(power,base)
        return acc
    lr = [a-b for a,b in zip(log_unit(num),log_unit(den))]
    lt = [field(0)] + [lr[j]/(2*(alpha**j-2)) for j in range(1,order+1)]
    theta = exponential(lt)
    assert theta[2] == field(-4) and theta[4] == field(F(-4,3))
    assert all(theta[j] == field(0) for j in range(1,order+1,2))
    theta_a = [t*alpha**j for j,t in enumerate(theta)]
    left = product(theta_a,theta_a)
    right = product(theta,theta)
    right = product(right,right)
    assert product(left,den) == product(right,num)
    assert 6*7**2-70 == 224 and 3*7**2-35 == 112
    for p in (3,5,11,13,17,19):
        split = pow((-7)%p,(p-1)//2,p) == 1
        for j in range(1,order+1):
            for value, permitted in [
                (lt[j],0 if split else int((j-p-1)%(p*p-1)==0)),
                (theta[j],0 if split else j//(p+1))]:
                assert value.b == 0
                denominator = (value.a*factorial(j)).denominator
                for _ in range(permitted):
                    if denominator%p == 0:
                        denominator //= p
                assert denominator%p != 0
    print('degree-two isogeny and normalized section equation verified through order', order)
    for j in (2,4,6,8):
        print(f'u^{j}: ({theta[j].a}) + ({theta[j].b})*sqrt(-7)')


if __name__ == '__main__':
    main()
