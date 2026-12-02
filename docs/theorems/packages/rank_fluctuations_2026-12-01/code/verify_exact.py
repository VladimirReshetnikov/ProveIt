"""Exact quadratic Gauss-sum census on binary Grassmannians.

Pure Python, arbitrary-precision integers. q(x,y)=x dot y on F_2^(2m).
Returns the number of k-subspaces at every integer Walsh bias.
This is a verification artifact, not a substitute for the proof.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import prod
import argparse
import json
from pathlib import Path


def gaussian(n, k, q=2):
    if k < 0 or k > n:
        return 0
    k = min(k, n-k)
    a = prod(q**(n-i)-1 for i in range(k))
    b = prod(q**(k-i)-1 for i in range(k))
    assert a % b == 0
    return a // b


def sp_order(a):
    return 2**(a*a) * prod(2**(2*i)-1 for i in range(1, a+1))


def gl_order(a):
    return prod(2**a-2**i for i in range(a))


def isotropic_count(m, d):
    a = prod(2**(2*(m-i))-1 for i in range(d))
    b = prod(2**(d-i)-1 for i in range(d))
    assert a % b == 0
    return a // b


def census(m, k):
    assert m >= 0 and 0 <= k <= 2*m
    c = 2*m-k
    out = Counter()
    radical = {}
    for d in range(k % 2, min(k, c)+1, 2):
        s, t = (k-d)//2, (c-d)//2
        nd = Fraction(sp_order(m-d), sp_order(s)*sp_order(t))
        assert nd.denominator == 1
        total = isotropic_count(m, d)*nd.numerator
        radical[d] = total
        # q vanishes on the polar radical with this exact probability.
        a = Fraction(2**(m-d)+1, 2**m+1)
        active = total*a
        assert active.denominator == 1
        out[0] += total-active.numerator
        for sign in (-1, 1):
            prob = Fraction((2**s+sign)*(2**t+sign),
                            2*(2**(s+t)+1))
            count = active*prob
            assert count.denominator == 1
            if count:
                out[sign*2**(d+s)] += count.numerator
    out += Counter()  # remove zero entries
    assert sum(out.values()) == gaussian(2*m, k)
    assert sum(radical.values()) == gaussian(2*m, k)
    return dict(sorted(out.items())), radical


def bases_rref(n, k):
    for pivots in combinations(range(n), k):
        free = [(i, j) for i, p in enumerate(pivots)
                for j in range(p+1, n) if j not in pivots]
        for bits in range(2**len(free)):
            rows = [1 << p for p in pivots]
            for z, (i, j) in enumerate(free):
                if (bits >> z) & 1:
                    rows[i] |= 1 << j
            yield rows


def exhaustive_census(m, k):
    mask = 2**m-1
    out = Counter()
    for rows in bases_rref(2*m, k):
        space = [0]
        for row in rows:
            space += [x ^ row for x in space]
        bias = sum((-1)**(((x & mask) & (x >> m)).bit_count() % 2)
                   for x in space)
        out[bias] += 1
    return dict(sorted(out.items()))


def normalized_even_moment(m, k, j):
    out, _ = census(m, k)
    return Fraction(sum(bias**(2*j)*count for bias, count in out.items()),
                    gaussian(2*m, k)*2**(k*j))


def quadratic_census(k):
    """Uniform degree-at-most-two Boolean polynomials with constant zero."""
    out = Counter()
    for d in range(k % 2, k+1, 2):
        s = (k-d)//2
        alt_count = Fraction(gaussian(k, d)*gl_order(2*s), sp_order(s))
        assert alt_count.denominator == 1
        alt_count = alt_count.numerator
        out[0] += alt_count*(2**k-2**(2*s))
        for sign in (-1, 1):
            sign_count = Fraction(2**(2*s)+sign*2**s, 2)
            assert sign_count.denominator == 1
            if sign_count:
                out[sign*2**(k-s)] += alt_count*sign_count.numerator
    out += Counter()
    assert sum(out.values()) == 2**(k*(k+1)//2)
    return dict(sorted(out.items()))


def exhaustive_quadratic_census(k):
    # A bit mask stores the complete truth table. Gray-code iteration changes
    # exactly one coefficient at each step, without recomputing truth tables.
    monomials = [(i,) for i in range(k)]
    monomials += list(combinations(range(k), 2))
    masks = [sum(1 << x for x in range(2**k)
                 if all((x >> i) & 1 for i in monomial))
             for monomial in monomials]
    table = 0
    out = Counter({2**k: 1})
    for index in range(1, 2**len(masks)):
        changed = (index & -index).bit_length()-1
        table ^= masks[changed]
        out[2**k-2*table.bit_count()] += 1
    return dict(sorted(out.items()))


def fraction_record(value):
    return {'numerator': value.numerator, 'denominator': value.denominator,
            'decimal': float(value)}


def run_checks():
    records = {
        'scope': 'Finite binary linear algebra only; no elliptic curve or number field is constructed.',
        'grassmannians': [], 'quadratic_ensembles': [], 'middle_dimension_moments': []}
    for m in range(4):
        for k in range(2*m+1):
            exact, _ = census(m, k)
            brute = exhaustive_census(m, k)
            assert exact == brute, (m, k, exact, brute)
            records['grassmannians'].append({'m': m, 'k': k,
                'subspaces': sum(exact.values()), 'bias_histogram': exact,
                'exhaustive_agreement': True})
    print('PASS: 16 complete Grassmannians, m=0,1,2,3.')
    for k in range(6):
        exact = quadratic_census(k)
        brute = exhaustive_quadratic_census(k)
        assert exact == brute, (k, exact, brute)
        records['quadratic_ensembles'].append({'k': k,
            'polynomials': sum(exact.values()), 'bias_histogram': exact,
            'exhaustive_agreement': True})
    print('PASS: 6 complete quadratic coefficient ensembles, k=0,...,5.')
    print('Middle-dimension normalized even moments:')
    for k in (4, 8, 12, 20, 40):
        vals = [normalized_even_moment(k, k, j) for j in range(1, 7)]
        print(k, [float(v) for v in vals])
        records['middle_dimension_moments'].append({'m': k, 'k': k,
            'moments_2_4_6_8_10_12': [fraction_record(v) for v in vals]})
    print('Limits:', [prod(2**i+1 for i in range(1, j)) for j in range(1, 5)])
    print('Exact m=3,k=3 bias census:', census(3, 3)[0])
    records['limiting_even_moments_2_through_12'] = [prod(2**i+1 for i in range(1, j)) for j in range(1, 7)]
    return records


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--json', type=Path, help='Write deterministic exact verification records.')
    args = parser.parse_args()
    records = run_checks()
    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps(records, indent=2, sort_keys=True)+'\n')
        print(f'Wrote {args.json}')
