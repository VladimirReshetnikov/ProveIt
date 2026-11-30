"""Exact simultaneous lower bounds for all regularized Dirichlet factors at a modulus.

Every certificate has a real rational centre in [1/2,2]. It covers a complex
disk, with the Euclidean clearance from the centre specified by its radius.
The producer uses elimination. The verifier only constructs the truncation,
convolves two rational vectors and checks strict rational inequalities.
"""
from fractions import Fraction as Q
from math import gcd, isqrt
import argparse
import json
from pathlib import Path


def units(q):
    if q < 1:
        raise ValueError("modulus must be positive")
    return [a for a in range(q) if gcd(a, q) == 1]


def power_floor(n, sigma, bits):
    """Largest integer u with u/2^bits <= n^(-a/b), for a/b=sigma>0."""
    a, b = sigma.numerator, sigma.denominator
    scale = 1 << bits
    cap = (scale**b) // n**a
    low, high = 0, scale + 1
    while high - low > 1:
        mid = (low + high) // 2
        if mid**b <= cap:
            low = mid
        else:
            high = mid
    return low


def period(q, twist):
    if twist == 1:
        return q
    if (twist < 3 or twist % 2 == 0 or gcd(q, twist) != 1
            or any(twist % j == 0 for j in range(2, isqrt(twist)+1))):
        raise ValueError("the twist must be an odd prime coprime to the modulus")
    return q*twist


def truncation(q, sigma, cutoff, bits, twist=1):
    length = period(q, twist)
    if not (Q(1, 2) <= sigma <= 2 and cutoff >= 1
            and cutoff % length == 0 and bits >= 1):
        raise ValueError("invalid centre, precision or complete-period cutoff")
    group = units(q)
    size = len(group)
    numerators = dict.fromkeys(group, 0)
    scale = 1 << bits
    for n in range(1, cutoff+1):
        residue = n % q
        if residue in numerators:
            symbol = 1 if twist == 1 else pow(n, (twist-1)//2, twist)
            sign = -1 if twist > 1 and symbol == twist-1 else symbol
            numerators[residue] += sign*power_floor(n, sigma, bits)
    approx = [Q(numerators[g], scale) for g in group]
    end = Q(power_floor(cutoff, sigma, bits), scale)
    if twist != 1:
        return approx, length*(end + Q(1, scale)) + Q(cutoff, scale)
    mu = Q(size, q)
    correction = ((sigma-2)*sum(approx) + mu*cutoff*end)/size
    vector = [a+correction for a in approx]
    error = q*(end + Q(1, scale)) + Q(2*cutoff, scale)
    return vector, error


def table(q):
    group = units(q)
    # Entry (g,h) receives a_{g h^{-1}}. For q=1 the unit and its inverse are 0.
    return [[group.index(g*pow(h, -1, q) % q) for h in group] for g in group]


def inverse(q, vector):
    rows = [[vector[i] for i in row]+[Q(g == 1 % q)]
            for g, row in zip(units(q), table(q))]
    n = len(rows)
    for j in range(n):
        pivot = next((i for i in range(j, n) if rows[i][j]), None)
        if pivot is None:
            raise ValueError("singular group-algebra element")
        rows[j], rows[pivot] = rows[pivot], rows[j]
        a = rows[j][j]
        rows[j] = [v/a for v in rows[j]]
        for i in range(n):
            if i != j and rows[i][j]:
                a = rows[i][j]
                rows[i] = [u-a*v for u, v in zip(rows[i], rows[j])]
    return [r[-1] for r in rows]


def bounds(q, vector, weights, error, radius, twist=1):
    if len(vector) != len(weights) or not 0 <= radius <= Q(1, 8):
        raise ValueError("wrong certificate size or radius")
    norm = sum(map(abs, weights))
    if not norm:
        raise ValueError("zero candidate inverse")
    residual = sum(abs(Q(g == 1 % q)-sum(vector[i]*w for i, w in zip(row, weights)))
                   for g, row in zip(units(q), table(q)))
    return (1-residual)/norm-error-64*(period(q, twist)+1)*radius


def parse_record(record):
    q, sigma = record['q'], Q(record['centre'])
    radius, lower = Q(record['radius']), Q(record['margin'])
    twist = record.get('twist', 1)
    vector, error = truncation(q, sigma, record['N'], record['bits'], twist)
    bound = bounds(q, vector, list(map(Q, record['inverse'])), error, radius, twist)
    return lower > 0 and bound >= lower


def produce(q, sigma, cutoff, twist=1):
    bits = 30
    vector, error = truncation(q, sigma, cutoff, bits, twist)
    # Round only the candidate inverse. Every output goes through the rational verifier.
    scale = 1 << 20
    weights = [Q(round(a*scale), scale) for a in inverse(q, vector)]
    point = bounds(q, vector, weights, error, Q(0), twist)
    if point <= 0:
        raise ValueError("insufficient truncation for this certificate")
    # Round strict margins and choose a radius which uses no more than half of that bound.
    lower = Q(max(1, (point*128).numerator//(point*128).denominator), 256)
    radius = min(Q(1, 8), lower/(64*(period(q, twist)+1)))
    record = dict(q=q, centre=str(sigma), N=cutoff, bits=bits,
                  inverse=list(map(str, weights)), radius=str(radius), margin=str(lower))
    if twist != 1:
        record['twist'] = twist
    if not parse_record(record):
        raise ValueError("produced certificate did not verify")
    return record


def examples():
    untwisted = [produce(q, sigma, 256*q)
            for q in (1, 3, 4, 5, 8, 12, 15, 16)
            for sigma in (Q(3, 4), Q(1), Q(5, 4))]
    twisted = [produce(q, Q(3, 4), 512*q*d, d)
               for q, d in ((1, 7), (4, 3), (5, 3), (8, 7))]
    return untwisted + twisted


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--regenerate', action='store_true')
    args = parser.parse_args()
    output = Path(__file__).with_name('certificates.json')
    if args.regenerate:
        output.write_text(json.dumps(examples(), indent=2)+'\n', newline='\n')
    data = json.loads(output.read_text())
    assert all(parse_record(record) for record in data)
    for record in data:
        assert not parse_record(dict(record, margin='10'))
        corrupted = record['inverse'].copy()
        corrupted[0] = str(Q(corrupted[0])+100)
        assert not parse_record(dict(record, inverse=corrupted))
    print(f'{len(data)} simultaneous zero-free disks verified with exact rational arithmetic.')
    print(f'{2*len(data)} corrupted records rejected.')
    for r in data:
        if r['q'] in (5, 8) and r['centre'] == '3/4' and 'twist' not in r:
            print('q={q}, centre={centre}, radius={radius}, margin={margin}, N={N}'.format(**r))


if __name__ == '__main__':
    main()
