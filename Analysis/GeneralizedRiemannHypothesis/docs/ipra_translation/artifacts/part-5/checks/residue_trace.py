#!/usr/bin/env python3
"""Exact checks of exponent descent, residue moments, and geometric root counts."""
from math import comb, gcd, isqrt

def is_prime(p):
    return p >= 2 and all(p % i != 0 for i in range(2, isqrt(p)+1))

def extended(m, L):
    x, y = m, L
    a, b, c, d = 1, 0, 0, 1
    while y:
        q, r = divmod(x, y)
        x, y = y, r
        a, b, c, d = c, d, a-q*c, b-q*d
    return x, a, b

def moments(p):
    sums = [sum(pow(r, e, p) for r in range(p)) % p for e in range(p-1)]
    assert sums[0] == 0
    for e in range(1, p-1):
        assert sum(comb(e+1, j) * sums[j] for j in range(e+1)) % p == 0
        assert gcd(e+1, p) == 1 and sums[e] == 0
    return sums

def trace(p, d, sums):
    t, rem = divmod(p-1, d)
    assert rem == 0
    count = 0
    total = 0
    for r in range(1, p):
        y = pow(r, d, p)
        u, j = 1, 0
        for _ in range(t):
            assert (y*j+1-j-u) % p == 0
            u, j = (y*u) % p, (j+u) % p
        assert u == 1 and j == (t * (y == 1)) % p
        total += j
        count += (y == 1)
    assert total % p == (p-1+sum(sums[d*i] for i in range(1,t))) % p
    assert t*count % p == p-1 and count == d
    return count

def main():
    orientations = set()
    joint_cases = trace_cases = 0
    for p in range(2, 68):
        if is_prime(p):
            sums = moments(p)
            for d in range(1, p):
                if (p-1) % d == 0:
                    trace(p, d, sums)
                    trace_cases += 1
        for m in range(1, 28):
            for L in range(1, 19):
                d, a, b = extended(m, L)
                assert d == gcd(m,L) and m*a+L*b == d
                if a >= 0 and b <= 0:
                    orientations.add('forward')
                    assert m*a == L*(-b)+d
                else:
                    orientations.add('reverse')
                    assert L*b == m*(-a)+d
                left = right = 0
                for word in range(p):
                    r = (-word) % p
                    is_m = pow(r,m,p)==1
                    is_L = pow(r,L,p)==1
                    left += is_m and is_L
                    right += pow(r,d,p)==1
                    assert left == right
                    if is_L:
                        assert pow(r,m,p)==pow(r,m%L,p)
                    if pow(r,L+1,p)==r and is_m:
                        assert is_L
                joint_cases += 1
    assert orientations == {'forward','reverse'}
    assert [r for r in range(15) if pow(r,2,15)==1] == [1,4,11,14]
    print(f'PASS: {trace_cases} prime/divisor trace counts; {joint_cases} prefix-intersection triples; both signs.')
if __name__ == '__main__':
    main()
