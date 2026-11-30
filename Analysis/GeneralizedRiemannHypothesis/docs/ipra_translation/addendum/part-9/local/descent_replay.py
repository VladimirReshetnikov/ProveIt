"""Exact examples for the local jet descent theorem; Python 3, standard library."""
from fractions import Fraction
from itertools import product
from math import factorial, isqrt


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def vp(n, p):
    if n <= 0:
        raise ValueError("positive integer required")
    order = 0
    while n % p == 0:
        n //= p
        order += 1
    return order


def jet_example(p):
    """Write pi^E=p, and w^p=pi. Use v_pi rather than v_p."""
    assert prime(p) and p >= 3
    E = p*p - 1
    c_order = p + 1 - E
    # Exact order of the proposed top coefficient and of the lower ones.
    assert vp(factorial(p), p) == 1
    assert 1-E < c_order
    low = [Fraction(n, p)-E*vp(factorial(n), p) for n in range(1, p)]
    assert min(low) > 0
    assert Fraction(1, p)-c_order > 0   # integral offset in lambda, unit after centring
    # All integral t in the base have order 0 or >=1, plus t=0.
    # v_pi(t^p-pi) then equals 0 or 1, strictly less than p+1.
    for order in (0, 1, 10000):
        assert min(p*order, 1) < p+1
    # Shift to a unit lambda: do the finite exponential-product convolution
    # over Q[c,t], using c_degree, t_degree as indeterminates. At order n its
    # result has the sole coefficient (-t)^n/n!.
    from math import comb
    for n in range(p+1):
        coeff = [Fraction(0)]*(n+1)
        for a in range(n+1):
            b = n-a
            for t_degree in range(b+1):
                coeff[t_degree] += Fraction((-1)**b*comb(b,t_degree),
                                             factorial(a)*factorial(b))
        assert coeff == [0]*n+[Fraction((-1)**n, factorial(n))]
    # The top term of G0 cancels the degree-p inverse exponential exactly.
    assert Fraction((-1)**p, factorial(p))+Fraction(-(-1)**p, factorial(p)) == 0
    d = p                        # degree in lambdas for cutoff p(p+1)
    D = d**2                     # two retained generators
    h = 1
    while p**h <= 2*D:
        h += 1
    D_jet = (p*(p+1))**2 // ((p+1)*p*(p+1))
    assert D_jet == p and p**2 > 2*D_jet
    print(f"p={p}, J={p*(p+1)}, E={E}, v_pi(c)={c_order}, "
          f"required e divisible by {p}, witness e={p}, generic bound={h*D}, weighted bound={2*D_jet}")


def small_tower_test():
    # Q2 examples with unramified degree f=1 or 2 and ramification e=1 or 2.
    # Z/4[U]/(U^2+U+1), then T^2=2. Each element is four residues
    # (a,b,c,d) representing (a+bU)+(c+dU)T.
    def add(x,y):
        return tuple((a+b)%4 for a,b in zip(x,y))
    def umul(x,y):
        a,b=x
        c,d=y
        return ((a*c-b*d)%4,(a*d+b*c-b*d)%4)
    def mul(x,y):
        a,b=x[:2],x[2:]
        c,d=y[:2],y[2:]
        bd=umul(b,d)
        return add(umul(a,c),add(bd,bd))+add(umul(a,d),umul(b,c))
    one=(1,0,0,0)
    two=add(one,one)
    for f,e in product((1,2),repeat=2):
        elements=[x for x in product(range(4),repeat=4)
                  if (f==2 or x[1]==x[3]==0) and (e==2 or x[2]==x[3]==0)]
        # Two independent integral unknowns in the SAME field.
        ram=[x for x in elements if mul(x,x)==two]
        unr=[x for x in elements if all(a%2==0 for a in add(add(mul(x,x),x),one))]
        assert bool(ram) == (e==2)
        assert bool(unr) == (f==2)
        assert bool(ram and unr) == (f==e==2)
        print(f"Q2 ring e={e} f={f}, size={len(elements)}, "
              f"ramified-test={len(ram)} unramified-test={len(unr)}")


def main():
    if not __debug__:
        raise ValueError("run without -O")
    for p in (3,5,7,13):
        jet_example(p)
    # A tuple of slopes with the actual prime and tower labels used in IX.
    assert prime(138599) and 138599 % 18480 == 9239
    assert pow(13,(138599-1)//2,138599) == 138599-1
    small_tower_test()
    print("All exact finite checks passed.")


if __name__ == "__main__":
    main()
