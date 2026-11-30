"""Exact checks of the two comparison budgets, including their boundary."""
from fractions import Fraction as F
from random import Random


def main():
    rng = Random(352)
    for _ in range(1500):
        n = rng.randrange(1, 100)
        r = rng.randint(0, n//10)
        v = n+r
        u,h = rng.randrange(100),rng.randrange(1200)
        capacity = r*h + (n-9*r)*u
        assert 10*capacity == 10*r*h + 9*(11*n-10*v)*u + n*u
        assert 10*capacity >= n*u
        b = rng.randrange(20)
        H = h + 7*u+2*b
        C = rng.randint(0, v*b//r) if r else rng.randrange(2500)
        j = rng.randint(0, 6*v*u)
        worst = F((n+v)*u+v*b+j+r*(C-H), n)
        assert worst <= 8*u+2*b
    n,v,u,H=10,11,10,0
    assert (11*n*u-(n+9*v)*u+(v-n)*H) == F(n*u,10)
    # A compatible signed covolume meeting the lower row with equality.
    V=v*H-9*v*u
    assert F(n*(H+u)-V+10,n) == 11*u
    assert F(n*(H+u)-V+20,n) > 11*u
    assert (8+F(2,128))*(1+F(1,128))**4 < 9
    print("PASS: 1500 coarse and retained-cost identities and budget comparisons")
    print("PASS: uniform coarse reserve nU/10 is attained; overspending can violate 11U")
    print("PASS: exact rational single-scale constant at x^epsilon=128 is below 9")


if __name__ == "__main__":
    main()
