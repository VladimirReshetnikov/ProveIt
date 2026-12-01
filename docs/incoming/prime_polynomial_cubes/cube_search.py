#!/usr/bin/env python3
"""Find and independently check finite shifted-prime-square cube examples.
Only the Python standard library is needed. Numerical experiments do not
verify the asymptotic theorem or the imported analytic results.
"""
import argparse
import json
import math
from pathlib import Path


def primes_upto(n):
    flags = bytearray(b'\x01') * (n+1)
    flags[:2] = b'\x00\x00'
    for p in range(2, math.isqrt(n)+1):
        if flags[p]:
            flags[p*p:n+1:p] = b'\x00' * ((n-p*p)//p+1)
    return [p for p in range(2, n+1) if flags[p]]


def mul_mod_f(a, b, p):
    """Multiply in F_p[X]/(X^3-4X+1), using X^3=4X-1."""
    t = [0]*5
    for i in range(3):
        for j in range(3):
            t[i+j] += a[i]*b[j]
    for i in (4,3):
        t[i-2] += 4*t[i]
        t[i-3] -= t[i]
    return tuple(x % p for x in t[:3])


def splits_s3(p):
    """For prime p != 229, test X^p=X modulo the cubic."""
    if p == 229:
        return False
    x, ans, e = (0,1,0), (1,0,0), p
    while e:
        if e & 1:
            ans = mul_mod_f(ans,x,p)
        x = mul_mod_f(x,x,p)
        e >>= 1
    return ans == (0,1,0)


def is_prime(n):
    if n < 2:
        return False
    return all(n % d for d in range(2, math.isqrt(n)+1))


def check_certificate(cert):
    q = cert['generator_primes']
    steps = [(p-1)**cert['k'] for p in q]
    assert len(set(q)) == len(q) and all(is_prime(p) for p in q)
    assert steps == cert['steps']
    S = {0}
    for d in steps:
        T = {s+d for s in S}
        assert not (S & T)
        S |= T
    assert len(S) == 2**len(q)
    for base in cert['bases']:
        for s in S:
            v = base+s
            assert cert['lo'] <= v <= cert['hi'] and is_prime(v)
            if cert['field'] == 's3':
                # Independent direct root test, not modular exponentiation.
                assert v != 229
                roots = [x for x in range(v) if (x*x*x-4*x+1) % v == 0]
                assert len(roots) == 3
            elif cert['field'] == 'gaussian':
                assert v % 4 == 1
    assert cert['vertices_first_base'] == sorted(cert['bases'][0]+s for s in S)
    return True


def search(lo, hi, r, k, field, max_bases=5):
    if not (2 <= lo <= hi and r >= 1 and k >= 2):
        raise ValueError('invalid parameters')
    pp = primes_upto(hi)
    # Bit index i encodes the integer lo+i. Avoid O(N^2) repeated big-int writes.
    bits = bytearray((hi-lo+8)//8)
    for p in pp:
        if p < lo or (field == 's3' and not splits_s3(p)) or (field == 'gaussian' and p%4 != 1):
            continue
        i = p-lo
        bits[i//8] |= 1 << (i%8)
    A = int.from_bytes(bits, 'little')
    B = A
    D = [((p-1)**k,p) for p in pp if (p-1)**k <= hi-lo]
    S, steps, gen, counts = {0}, [], [], [B.bit_count()]
    for j in range(r):
        F = {s-t for s in S for t in S if s>t}
        best = (0, None, None, 0)
        for d,p in D:
            if d in F:
                continue
            I = B & (B >> d)
            n = I.bit_count()
            if n > best[0]:
                best = (n,d,p,I)
        n,d,p,I = best
        if not n:
            break
        S |= {s+d for s in S}
        steps.append(d); gen.append(p); counts.append(n); B=I
    if len(steps) != r:
        return {'status':'search did not reach requested dimension','reached':len(steps),'intersection_counts':counts}
    bases = []
    left = B
    while left and len(bases) < max_bases:
        bit = left & -left
        bases.append(lo+bit.bit_length()-1)
        left ^= bit
    cert = {'status':'success','field':field,'lo':lo,'hi':hi,'k':k,'generator_primes':gen,
            'steps':steps,'intersection_counts':counts,'number_of_bases':B.bit_count(),
            'bases':bases,'vertices_first_base':sorted(bases[0]+s for s in S)}
    check_certificate(cert)
    return cert


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lo',type=int,default=100000)
    p.add_argument('--hi',type=int,default=500000)
    p.add_argument('--dimension',type=int,default=3)
    p.add_argument('--k',type=int,default=2)
    p.add_argument('--field',choices=['rational','gaussian','s3'],default='s3')
    p.add_argument('--output',type=Path)
    p.add_argument('--verify',type=Path)
    args=p.parse_args()
    if args.verify:
        assert check_certificate(json.loads(args.verify.read_text()))
        print('certificate verified'); return
    result=search(args.lo,args.hi,args.dimension,args.k,args.field)
    s=json.dumps(result,indent=2)+'\n'
    if args.output: args.output.write_text(s)
    print(s,end='')

if __name__ == '__main__': main()
