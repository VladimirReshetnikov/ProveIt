#!/usr/bin/env python3
"""Exact finite checks and prime-cover examples. Run with Python 3.9 or later.

Standard library only. All primal and dual identities use integer or rational
arithmetic. The numerical examples use residue-class tables for actual primes.
"""

from fractions import Fraction
from itertools import count, product
from math import comb, isqrt


def layer(alphabet, length, weight):
    return comb(length, weight) * (alphabet - 1) ** weight


def krawtchouk(alphabet, length, degree, weight):
    """Sum of all characters in the frequency layer of the given degree."""
    return sum(
        (-1) ** i * (alphabet - 1) ** (degree - i)
        * comb(weight, i) * comb(length - weight, degree - i)
        for i in range(max(0, degree + weight - length), min(degree, weight) + 1)
    )


def radial_transform(alphabet, length, values):
    # For x of weight w, K_j(w) sums the characters at x over frequency layer j.
    return [
        sum(krawtchouk(alphabet, length, j, w) * values[j]
            for j in range(length + 1)) / Fraction(alphabet ** length)
        for w in range(length + 1)
    ]


def certify_one_ball(alphabet, length):
    """Certify the signed optimum by matching primal and dual objectives."""
    counts = [layer(alphabet, length - 1, j) for j in range(length)]
    total = alphabet ** (length - 1)
    before = 0
    for median, size in enumerate(counts):
        if 2 * (before + size) >= total:
            break
        before += size
    after = total - before - size
    tie = Fraction(after - before, size)
    cutoff = median + 1
    h = [1 if j < cutoff else -1 if j > cutoff else tie for j in range(length + 1)]
    assert max(map(abs, h)) <= 1 and h[0] == 1

    constant = alphabet * cutoff - (alphabet - 1) * length
    primal = [constant, 1] + [0] * (length - 1)
    transformed = radial_transform(alphabet, length, primal)
    mean = transformed[0]
    assert mean > 0
    assert all(a == Fraction(alphabet * (cutoff - j), alphabet ** length)
               for j, a in enumerate(transformed))
    assert all(h[j] * a == abs(a) for j, a in enumerate(transformed))
    norm = sum(layer(alphabet, length, j) * abs(a) for j, a in enumerate(transformed))
    ratio = norm / mean

    h_transform = radial_transform(alphabet, length, h)
    dual = [h_transform[0] - a for a in h_transform]
    assert dual[0] == dual[1] == 0
    assert min(dual) >= 0
    dual_moments = [a * alphabet ** length for a in radial_transform(alphabet, length, dual)]
    assert all(dual_moments[j] == -h[j] for j in range(1, length + 1))
    assert ratio == 1 + dual_moments[0]

    # Averaged indicator of the coordinate lines: feasible positive-definite
    # function. The code with coordinate sum zero supplies the packing lower bound.
    delsarte = [1, Fraction(1, length)] + [0] * (length - 1)
    spectral = radial_transform(alphabet, length, delsarte)
    assert min(spectral) >= 0 and 1 / spectral[0] == alphabet ** (length - 1)
    assert ratio <= 1 / spectral[0]
    if alphabet == 2:
        assert ratio == comb(length, length // 2)
    return cutoff, ratio, alphabet ** (length - 1)


def binary_walsh(values):
    """Unnormalized Walsh transform in binary mask order."""
    out = list(values)
    width = 1
    while width < len(out):
        for offset in range(0, len(out), 2 * width):
            for left in range(offset, offset + width):
                a, b = out[left], out[left + width]
                out[left], out[left + width] = a + b, a - b
        width *= 2
    return out


def certify_two_quartets():
    """Check the 256-point signed dual, including nonsymmetric frequencies."""
    weights = [bin(i).count("1") for i in range(16)]
    pairs = [(weights[i >> 4], weights[i % 16]) for i in range(256)]
    allowed = [s <= 1 and t <= 1 for s, t in pairs]
    f = [int(s == 1 and t == 1) for s, t in pairs]
    h = [(1 if s <= 2 else -1) * (1 if t <= 2 else -1) for s, t in pairs]
    spectrum = binary_walsh(f)
    assert sum(map(abs, spectrum)) == 36 * spectrum[0]
    # 36 - Hhat is 256 times the per-point dual mass.
    dual = [36 - y for y in binary_walsh(h)]
    assert min(dual) >= 0
    assert all(y == 0 for y, inside in zip(dual, allowed) if inside)
    moments = binary_walsh(dual)
    assert moments[0] == 256 * (36 - 1)
    assert all(abs(y) <= 256 for y in moments[1:])
    parity_code = [i for i, (s, t) in enumerate(pairs) if s % 2 == t % 2 == 0]
    assert len(parity_code) == 64
    assert all(not allowed[i ^ j] for i in parity_code for j in parity_code if i != j)


def primes():
    # The given examples finish at small limits; trial division keeps the verifier
    # independent of external number-theoretic libraries and stored prime tables.
    yield 2
    for candidate in count(3, 2):
        if all(candidate % d for d in range(3, isqrt(candidate) + 1, 2)):
            yield candidate


def character_table(alphabet, modulus):
    assert (modulus - 1) % alphabet == 0
    for generator in range(2, modulus):
        residues = [pow(generator, j, modulus) for j in range(modulus - 1)]
        if len(set(residues)) == modulus - 1:
            return {residue: exponent % alphabet for exponent, residue in enumerate(residues)}
    raise ValueError("No primitive root found")


def verify_prime_cover(alphabet, moduli, block_lengths=None, exact_one=False):
    """Determine the *least* cutoff covering all targets for radii one and zero."""
    length = len(moduli)
    block_lengths = block_lengths or (length,)
    assert sum(block_lengths) == length
    tables = [character_table(alphabet, modulus) for modulus in moduli]
    all_words = set(product(range(alphabet), repeat=length))
    missing_exact = set(all_words)
    missing_approx = set(all_words)
    last_approx = None
    for p in primes():
        if p in moduli:
            continue
        word = tuple(table[p % modulus] for table, modulus in zip(tables, moduli))
        missing_exact.discard(word)
        if missing_approx:
            block_balls = []
            start = 0
            for block_size in block_lengths:
                block = word[start:start + block_size]
                block_ball = set() if exact_one else {block}
                for i in range(block_size):
                    for symbol in range(alphabet):
                        if exact_one and symbol == block[i]:
                            continue
                        block_ball.add(block[:i] + (symbol,) + block[i+1:])
                block_balls.append(block_ball)
                start += block_size
            ball = {sum(blocks, ()) for blocks in product(*block_balls)}
            # A nonempty set immediately before the update certifies minimality.
            if missing_approx <= ball:
                last_approx = p, sorted(missing_approx)[0]
            missing_approx.difference_update(ball)
        if not missing_exact:
            assert last_approx is not None
            return last_approx, (p, word)


def main():
    for alphabet in range(2, 8):
        for length in range(1, 21):
            certify_one_ball(alphabet, length)
    print("All 120 exact primal/dual certificate checks passed (q=2..7, n=1..20).")
    print("q   n   cutoff     signed optimum    Delsarte optimum")
    for alphabet, length in [(2, 4), (2, 8), (2, 16), (3, 4), (3, 6), (4, 8), (5, 10)]:
        cutoff, signed, positive = certify_one_ball(alphabet, length)
        print(f"{alphabet:1} {length:3} {cutoff:8} {str(signed):>18} {positive:19}")

    certify_two_quartets()
    print("Two binary quartets: signed optimum 36, positive-definite optimum 64.")
    for alphabet, moduli in [(2, (3, 5, 7, 11, 13, 17, 19, 23)),
                             (3, (7, 13, 19, 31, 37, 43))]:
        print(f"Character orders q={alphabet}; prime moduli {moduli}")
        for radius, (prime, word) in zip([1, 0], verify_prime_cover(alphabet, moduli)):
            print(f"  radius {radius}: least common cutoff {prime}; last target {word}")
        if alphabet == 2:
            (prime, word), _ = verify_prime_cover(alphabet, moduli, (4, 4))
            print(f"  radius 1 in each quartet: least common cutoff {prime}; last target {word}")
            (prime, word), _ = verify_prime_cover(alphabet, moduli, (4, 4), exact_one=True)
            print(f"  exactly 1 error in each quartet: least common cutoff {prime}; last target {word}")


if __name__ == "__main__":
    main()
