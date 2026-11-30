"""Exact norm-one level classes at d=9239, with a nontrivial ideal-class carry."""
from math import gcd, isqrt

D = 9239
C = (D + 1) // 4
ELL = 19


def reduced_forms():
    forms = []
    for a in range(1, isqrt(D // 3) + 1):
        for b in range(-a, a + 1):
            c, rem = divmod(b*b + D, 4*a)
            if rem or c < a or gcd(gcd(a, b), c) != 1:
                continue
            if (abs(b) == a or a == c) and b < 0:
                continue
            forms.append((a, b, c))
    return forms


def mul(x, y, mod=None):
    a, b = x
    c, d = y
    out = (a*c - C*b*d, a*d + b*c + b*d)
    if mod is None:
        return out
    return tuple(z % mod for z in out)


def bar(x):
    a, b = x
    return (a+b, -b)


def norm(x):
    return mul(x, bar(x))[0]


def trace_pair(x, y):
    a, b = mul(x, bar(y))
    return 2*a+b


def principal_generator(k):
    # The prime (2,omega) and its powers are kernels of omega -> r mod 2^k.
    r = 0
    for j in range(1, k):
        if (r*r-r+C) % (1 << (j+1)):
            r += 1 << j
    modulus = 1 << k
    assert (r*r-r+C) % modulus == 0
    x, y = (modulus, 0), (-r, 1)
    while True:
        if norm(y) < norm(x):
            x, y = y, x
        q = (trace_pair(x,y) + norm(x)) // (2*norm(x))
        test = (y[0]-q*x[0], y[1]-q*x[1])
        if norm(test) >= norm(x):
            break
        y = test
    assert (x[0]+r*x[1]) % modulus == 0 and norm(x) == modulus
    return x


def residue(x):
    return tuple(a % ELL for a in x)


def sign_class(x):
    return min(residue(x), residue((-x[0], -x[1])))


def main():
    h = len(reduced_forms())
    assert h == 139 and all(h % p for p in range(2, isqrt(h)+1))
    assert all(D % p for p in range(2, isqrt(D)+1))
    assert all((x*x-x+C) % ELL for x in range(ELL))
    circle = [(a,b) for a in range(ELL) for b in range(ELL)
              if norm((a,b)) % ELL == 1]
    signs = {sign_class(x) for x in circle}
    assert len(circle) == 20 and len(signs) == 10
    # A residue generator divided by its conjugate is an explicit norm-one lift.
    for u in circle:
        t = (1+u[0], u[1]) if u != (ELL-1, 0) else (-1,2)
        assert norm(t) % ELL and mul(u, bar(t), ELL) == residue(t)
    gamma = principal_generator(h)
    # g_2^h lies in alpha K0, alpha=gamma/bar(gamma).
    # Removing alpha on the left at level 19 contributes bar(gamma)/gamma.
    num = mul(bar(gamma), bar(gamma), ELL)
    inv = pow(norm(gamma), -1, ELL)
    carry = residue((num[0]*inv, num[1]*inv))
    assert norm(carry) % ELL == 1
    unit = sign_class((1,0))
    order = 1
    power = sign_class(carry)
    while power != unit:
        power = sign_class(mul(power, carry, ELL))
        order += 1
        assert order <= len(signs)
    labels = {(k,r) for k in range(h) for r in signs}
    def advance(label):
        k, r = label
        return (k+1,r) if k+1 < h else (0, sign_class(mul(r, carry, ELL)))
    assert {advance(label) for label in labels} == labels
    remaining = labels.copy()
    cycles = []
    while remaining:
        start = min(remaining)
        x = start
        length = 0
        while x in remaining:
            remaining.remove(x)
            length += 1
            x = advance(x)
        assert x == start and length == h*order
        cycles.append(length)
    print(f'd={D}, h={h}, level={ELL}, marked classes={len(labels)}')
    print(f'generator of p^{h} in basis 1,omega: {gamma}')
    print(f'carry residue={carry}, order modulo signs={order}, cycles={cycles}')


if __name__ == '__main__':
    main()
