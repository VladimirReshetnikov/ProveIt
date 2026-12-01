#!/usr/bin/env python3
"""Finite arithmetic checks for the trigonometric Hilbert-space surface.

For one representative k per antipodal frequency pair we use the coordinate
pair b_k (cos(2 pi k.x), sin(2 pi k.x)). Computations are floating point.
Exact identities and the infinite-dimensional limits are proved in the paper.
"""

from math import cos, fsum, isclose, log, pi, sin, sqrt


def frequencies(n):
    for i in range(0, n + 1):
        for j in range(-n, n + 1):
            if i > 0 or j > 0:
                radius = max(i, abs(j))
                yield i, j, 1.0 / (radius**2 * log(2 + radius))


def check(n):
    modes = list(frequencies(n))
    assert len(modes) == 2 * n * (n + 1)
    b_sum = fsum(b for _, _, b in modes)
    # Each shell of max norm r has 4r representatives.
    assert isclose(b_sum, fsum(4.0 / (r * log(2 + r)) for r in range(1, n + 1)))
    # Summing squares over the reflected/rotated shell gives equal diagonal entries.
    g11 = (2*pi)**2 * fsum((b*i)**2 for i, _, b in modes)
    g22 = (2*pi)**2 * fsum((b*j)**2 for _, j, b in modes)
    g12 = (2*pi)**2 * fsum(b*b*i*j for i, j, b in modes)
    assert isclose(g11, g22, rel_tol=1e-13) and abs(g12) <= 1e-12

    # Test normalized enclosure and dual equality at three torus points.
    for x, y in ((0.0, 0.0), (0.137, 0.319), (0.5, 0.875)):
        enclosure = []
        pairing = []
        for i, j, b in modes:
            angle = 2*pi*(i*x + j*y)
            c, s = cos(angle), sin(angle)
            # Two equal squared semiaxes b * sum_k b_k for each frequency.
            enclosure.append(((b*c)**2 + (b*s)**2) / (b*b_sum))
            pairing.append(sqrt(2) * b * (c*c + s*s))
        assert isclose(fsum(enclosure), 1.0, rel_tol=1e-13)
        assert isclose(fsum(pairing), sqrt(2)*b_sum, rel_tol=1e-13)
    return len(modes), sqrt(g11), sqrt(2)*b_sum


if __name__ == '__main__':
    print('shell cutoff   mode pairs   metric scale sqrt(g11)   minimum HS norm')
    for cutoff in (1, 2, 4, 8, 16, 32, 64, 128):
        pairs, scale, hs = check(cutoff)
        print(f'{cutoff:12d}   {pairs:10d}   {scale:22.7f}   {hs:15.7f}')
