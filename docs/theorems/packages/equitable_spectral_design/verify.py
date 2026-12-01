#!/usr/bin/env python3
"""Finite sanity checks for equitable spectral designs.

Requires Python 3 and numpy. The main 12x12 example and all its admissible
maximal minors are checked exactly with integer arithmetic. Fourier checks
are numerical (double precision), not a verification of the imported theorem.
"""
import itertools as it
import math
import random
from pathlib import Path
import numpy as np


def circulant(word):
    w = np.asarray(word, dtype=np.int64)
    n = len(w)
    return w[(np.arange(n)[None, :] - np.arange(n)[:, None]) % n]


def sylvester(m):
    H = np.ones((1, 1), dtype=np.int64)
    while len(H) < m:
        H = np.block([[H, H], [H, -H]])
    if len(H) != m:
        raise ValueError('m must be a power of 2')
    return H


def block_design(H, words):
    """One sign word for each nonconstant Hadamard column."""
    H = np.array(H, dtype=np.int64)
    m = len(H)
    assert H.shape == (m, m) and np.all(H[:, 0] == 1)
    assert np.array_equal(H.T @ H, m * np.eye(m, dtype=np.int64))
    assert len(words) == m - 1 and all(len(w) > 0 for w in words)
    r = sum(map(len, words))
    A = np.zeros((r*m, r*m), dtype=np.int64)
    offset = 0
    for j, w in enumerate(words, 1):
        assert set(w) <= {-1, 1}
        c = np.zeros(r, dtype=np.int64)
        c[offset:offset+len(w)] = w
        h = H[:, j]
        A += np.kron(circulant(c), np.outer(h, h))
        offset += len(w)
    return A


def check_block_balance(A, r, m):
    assert A.shape == (r*m, r*m) and np.all(np.abs(A) == 1)
    blocks = A.reshape(r, m, r, m)
    assert np.all(blocks.sum(axis=1) == 0)
    assert np.all(blocks.sum(axis=3) == 0)


def det_bareiss(mat):
    """Fraction-free exact determinant, with row pivoting."""
    a = [list(map(int, row)) for row in mat]
    n = len(a)
    previous, sign = 1, 1
    for k in range(n-1):
        if not a[k][k]:
            pivot = next((j for j in range(k+1, n) if a[j][k]), None)
            if pivot is None:
                return 0
            a[k], a[pivot] = a[pivot], a[k]
            sign *= -1
        p = a[k][k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                num = a[i][j]*p - a[i][k]*a[k][j]
                assert num % previous == 0
                a[i][j] = num // previous
            a[i][k] = 0
        previous = p
    return sign * a[-1][-1] if n else 1


def exact_example():
    r, m = 3, 4
    n, d = r*m, r*(m-1)
    A = block_design(sylvester(m), [[1], [1], [1]])
    check_block_balance(A, r, m)
    Qm = np.kron(np.eye(r, dtype=np.int64), m*np.eye(m, dtype=np.int64)-np.ones((m,m),dtype=np.int64))
    # Exact identity AA^T = 16 Q. Avoid rational arithmetic by multiplying by m.
    assert np.array_equal(m*(A@A.T), 16*Qm)
    B = (1+A)//2
    assert np.array_equal(4*m*(B@B.T), n*m*np.ones((n,n),dtype=np.int64)+16*Qm)
    for i, j in it.product(range(r), repeat=2):
        block = A[i*m:(i+1)*m, j*m:(j+1)*m]
        assert np.array_equal(block, np.outer(block[:,0],block[0,:])*block[0,0])
    keep = [tuple(i for i in range(n) if i not in omit) for omit in it.product(*[range(j*m,(j+1)*m) for j in range(r)])]
    count = 0
    for I, J in it.product(keep, repeat=2):
        assert abs(det_bareiss(A[np.ix_(I,J)])) == 4096
        count += 1
    # Exhaustively test all forbidden row selections against one admissible column set.
    good = set(keep)
    bad = [I for I in it.combinations(range(n), d) if I not in good]
    for I in bad:
        assert det_bareiss(A[np.ix_(I,keep[0])]) == 0
        assert det_bareiss(A[np.ix_(keep[0],I)]) == 0
    np.savetxt(Path(__file__).parent / 'example_A.csv', A, fmt='%d', delimiter=',')
    np.savetxt(Path(__file__).parent / 'example_B.csv', B, fmt='%d', delimiter=',')
    print(f'Exact n={n}, r={r}, m={m}: AA^T=16Q; {count} admissible minors all |det|=4096.')
    print(f'All {len(bad)} structurally forbidden row sets and column sets tested against one admissible counterpart.')
    print('Exact common-neighbor matrix identity and rank-one blocks passed.')


def balance_random(word, r, rng):
    t = list(word)
    n = len(t)
    assert n % r == 0 and (n//r)%2 == 0
    for a in range(r):
        ids = list(range(a,n,r))
        S = sum(t[j] for j in ids)
        if S:
            sgn = 1 if S>0 else -1
            chosen = rng.sample([j for j in ids if t[j] == sgn], abs(S)//2)
            for j in chosen:
                t[j] *= -1
    return t


def exhaustive_mean_check():
    word = np.array([1,1,-1,1,-1,1,1,1,-1,-1,1,-1], dtype=np.int64)
    n, r, m = len(word), 3, 4
    P = np.fft.fft(word)
    Pparts = []
    choices = []
    S = []
    for a in range(r):
        ids = list(range(a,n,r))
        s = int(sum(word[ids])); S.append(s)
        masked = np.zeros(n, dtype=np.int64); masked[ids] = word[ids]
        Pparts.append(np.fft.fft(masked))
        choices.append(list(it.combinations([j for j in ids if word[j]*s>0],abs(s)//2)))
    Pparts = np.array(Pparts)
    for k in range(n):
        assert np.isclose(sum(abs(Pparts[:,k])**2), sum(abs(P[(k+l*m)%n])**2 for l in range(r))/r)
    samples = []
    for flip_tuple in it.product(*choices):
        t=word.copy()
        for group in flip_tuple:
            for j in group: t[j] *= -1
        assert all(sum(t[a::r])==0 for a in range(r))
        samples.append(np.fft.fft(t)-P)
    mean = np.mean(samples, axis=0)
    predicted = -sum(abs(s)/(m+abs(s))*p for s,p in zip(S,Pparts))
    nonH = [k for k in range(n) if k%m]
    assert np.allclose(mean[nonH],predicted[nonH])
    print(f'Balancing mean and Fourier alias identity checked numerically over all {len(samples)} corrections.')


def finite_spectral_checks():
    rng = random.Random(20261201)
    for n,r in [(24,3),(80,5),(120,10)]:
        word = [rng.choice([-1,1]) for _ in range(n)]
        t=balance_random(word,r,rng)
        m=n//r
        assert all(sum(t[a::r])==0 for a in range(r))
        P=np.fft.fft(word); T=np.fft.fft(t)
        b=max(1,max(abs(P))/math.sqrt(n))
        K=sum(a!=c for a,c in zip(word,t))
        assert K<=b*math.sqrt(r*n)/2+1e-10
        H=list(range(0,n,m)); nonH=[k for k in range(n) if k%m]
        assert np.max(abs(T[H]))<1e-10
        bound=b*b*r+8*math.sqrt(b/2*math.sqrt(r*n)*math.log(8*n))
        assert np.max(abs(T[nonH]-P[nonH]))<=bound+1e-10
        assert np.allclose(np.sort(abs(T)),np.sort(np.linalg.svd(circulant(t),compute_uv=False)))
        print(f'Finite balancing check n={n}, r={r}, flips={K}, max observed correction={max(abs(T[nonH]-P[nonH])):.6g}.')
    # Test mixed radix identity and exact balance with toy sign words, not ultraflat witnesses.
    p=[1,1,-1,1,1]; b=[1,-1,1,-1,-1,1,1,-1]
    r,m=len(p),len(b); n=r*m
    t=[p[a]*b[j] for j in range(m) for a in range(r)]
    assert all(sum(t[a::r])==0 for a in range(r))
    z=np.exp(-2j*np.pi*np.arange(n)/n)
    pvals=sum(c*z**a for a,c in enumerate(p))
    bvals=sum(c*z**(r*j) for j,c in enumerate(b))
    assert np.allclose(np.fft.fft(t),pvals*bvals)
    print('Mixed-radix spectral factorization checked numerically.')
    for m,words in [(4,[[1,1,-1],[1,-1,1],[1,1,-1,1]]),(8,[[1,1,-1]]*7)]:
        r=sum(map(len,words)); n=r*m
        A=block_design(sylvester(m),words)
        check_block_balance(A,r,m)
        expected=[0.]*r
        for w in words:
            expected.extend(m*abs(np.fft.fft(w,n=r)))
        actual=np.linalg.svd(A,compute_uv=False)
        assert np.allclose(np.sort(expected),np.sort(actual))
        print(f'Block construction n={n}, r={r}, m={m}: spectral decomposition checked; contrast scale={n/math.sqrt(n-r):.6g}.')


def fixed_band_check():
    m = 4
    bands = [[1,-1,1,-1], [1,1,-1,-1]]
    # Sizes 1:2, as in the proof; toy words need not be ultraflat.
    words = [[1,1,-1], [1,-1,1,1,-1,1]]
    r = sum(map(len,words)); n = r*m
    T = np.zeros(n, dtype=np.int64)
    offset = 0
    for p,b in zip(words,bands):
        for a,x in enumerate(p):
            for j,y in enumerate(b):
                T[offset+a+r*j]=x*y
        offset += len(p)
    assert np.all(abs(T)==1)
    assert all(sum(T[a::r])==0 for a in range(r))
    fft = np.fft.fft(T)
    expected = []
    for k in range(n):
        if k%m == 0:
            expected.append(0.)
        else:
            j = 0 if k%m == 2 else 1
            expected.append(abs(np.fft.fft(words[j],n=n)[k])*abs(np.fft.fft(bands[j])[k%m]))
    assert np.allclose(abs(fft),expected)
    print('Fixed m=4 scalar-circulant spectral-band multiplexing checked numerically.')


if __name__ == '__main__':
    exact_example()
    exhaustive_mean_check()
    finite_spectral_checks()
    fixed_band_check()
    print('All checks passed. No asymptotic or Lean certification is implied.')
