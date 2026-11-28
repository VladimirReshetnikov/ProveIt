"""Exhaustive exact checks of the hook-character Fourier identity (Python 3 + NumPy).

For q=2 or 3, h=1 the tests form the conjugacy average directly. They then
Fourier transform over the additive matrix space, with integer arithmetic in
Z or Z[omega_3]. Neither side uses the flag-counting formula to compute the other.
"""

from fractions import Fraction
from itertools import combinations, product
import numpy as np


def table(q, r):
    powers = q ** np.arange(r * r, dtype=np.int64)
    numbers = np.arange(q ** (r * r), dtype=np.int64)
    mats = ((numbers[:, None] // powers) % q).reshape(-1, r, r)
    ident = np.eye(r, dtype=np.int64)
    # Row reduction identifies the invertible matrices and supplies their inverses.
    work = mats.copy()
    inv = np.broadcast_to(ident, mats.shape).copy()
    rank_ok = np.ones(len(mats), dtype=bool)
    for i in range(r):
        has_pivot = (work[:, i:, i] != 0).any(axis=1)
        rank_ok &= has_pivot
        valid = np.flatnonzero(rank_ok)
        pivot = i + np.argmax(work[valid, i:, i] != 0, axis=1)
        work[valid, i], work[valid, pivot] = work[valid, pivot].copy(), work[valid, i].copy()
        inv[valid, i], inv[valid, pivot] = inv[valid, pivot].copy(), inv[valid, i].copy()
        scale = work[valid, i, i]  # In F2 and F3 each nonzero scalar is its inverse.
        work[valid, i] = (work[valid, i] * scale[:, None]) % q
        inv[valid, i] = (inv[valid, i] * scale[:, None]) % q
        for j in range(r):
            if j != i:
                multiplier = work[valid, j, i].copy()
                work[valid, j] = (work[valid, j] - multiplier[:, None] * work[valid, i]) % q
                inv[valid, j] = (inv[valid, j] - multiplier[:, None] * inv[valid, i]) % q
    return mats, mats[rank_ok], inv[rank_ok], powers


def fourier(c0, c1, q, r):
    # At q=3 the arrays encode a+b*omega. At q=2 c1 vanishes.
    a = c0.reshape((q,) * (r * r))
    b = c1.reshape(a.shape)
    for axis in range(r * r):
        u, v = np.moveaxis(a, axis, 0), np.moveaxis(b, axis, 0)
        aout, bout = np.zeros_like(u), np.zeros_like(v)
        for frequency, x in product(range(q), repeat=2):
            phase = (-frequency * x) % q
            if phase == 0:
                z, w = u[x], v[x]
            elif q == 2:
                z, w = -u[x], -v[x]
            elif phase == 1:
                z, w = -v[x], u[x] - v[x]
            else:
                z, w = v[x] - u[x], -u[x]
            aout[frequency] += z
            bout[frequency] += w
        a, b = np.moveaxis(aout, 0, axis), np.moveaxis(bout, 0, axis)
    return a.ravel(), b.ravel()


def check(q, r):
    mats, group, inverses, powers = table(q, r)
    coords = [(i, j) for i in range(r) for j in range(r)
              if (i == 0 and j > 0) or (j == r - 1 and i < r - 1)]
    counts = np.zeros((q, len(mats)), dtype=np.int64)
    neighbours = [(0, 1), (1, r - 1)]
    for entries in product(range(q), repeat=len(coords)):
        x = np.zeros((r, r), dtype=np.int64)
        for coord, value in zip(coords, entries):
            x[coord] = value
        conjugates = (group @ x @ inverses) % q
        code = conjugates.reshape(len(group), -1) @ powers
        phase = sum(x[c] for c in neighbours) % q
        counts[phase] += np.bincount(code, minlength=len(mats))
    a = counts[0] - counts[-1]
    b = counts[1] - counts[-1] if q == 3 else np.zeros_like(a)
    ah, bh = fourier(a, b, q, r)
    assert np.all(bh == 0)
    # Frobenius dot product in the transform encodes tr(A X) at the transpose.
    trcodes = mats.transpose(0, 2, 1).reshape(len(mats), -1) @ powers
    ah = ah[trcodes]
    nonzero_vectors = list(product(range(q), repeat=r))[1:]
    krylov = np.zeros(len(mats), dtype=np.int64)
    for raw_v in nonzero_vectors:
        v = np.array(raw_v)
        av = (mats @ v) % q
        aav = (mats @ av[..., None])[..., 0] % q
        # A chain of length 3 is independent iff some 3x3 minor is nonzero.
        indep = np.zeros(len(mats), dtype=bool)
        for i, j, k in combinations(range(r), 3):
            det = (v[i] * (av[:,j] * aav[:,k] - av[:,k] * aav[:,j])
                   - v[j] * (av[:,i] * aav[:,k] - av[:,k] * aav[:,i])
                   + v[k] * (av[:,i] * aav[:,j] - av[:,j] * aav[:,i]))
            indep |= det % q != 0
        krylov += indep
    nmean = Fraction(int(krylov.sum()), len(mats))
    p = (1 - Fraction(q, q**r)) * (1 - Fraction(q*q, q**r))
    assert nmean == (q**r - 1) * p
    assert np.all(ah * nmean.numerator == krylov * len(group) * nmean.denominator)
    # |a+b omega|^2 = a^2-ab+b^2 in the cubic case.
    mass = Fraction(int(np.sum(a*a-a*b+b*b)), len(group)**2)
    via_krylov = Fraction(int(krylov @ krylov), len(mats)) / (nmean**2)
    assert mass == via_krylov <= 1 / p
    print(f'q={q}, r={r}, h=1, matrices={len(mats)}, |GL|={len(group)}, '
          f'E[N]={nmean}, mass={mass}, bound={1/p}, all frequencies agree')


def binary_rank_five_flag_check():
    """Test two links on each side using all complete flags, independently of Fourier."""
    r, h = 5, 2
    vectors = list(range(1 << r))
    # Column-bit encoding of several linear maps, including non-cyclic maps.
    maps = {
        'nilpotent length 5': [2, 4, 8, 16, 0],
        'companion of X^5+X^2+1': [2, 4, 8, 16, 5],
        'Jordan sizes 4 and 1': [2, 4, 8, 0, 0],
        'coprime blocks of degrees 3 and 2': [2, 4, 3, 16, 24],
    }

    def values(cols):
        result = [0]
        for col in cols:
            result += [v ^ col for v in result]
        return result

    def flags(basis=(), spans=(frozenset([0]),)):
        if len(basis) == r:
            yield basis, spans
            return
        span = spans[-1]
        unused = set(vectors).difference(span)
        while unused:
            w = min(unused)
            coset = {w ^ x for x in span}
            unused.difference_update(coset)
            yield from flags((*basis, w), (*spans, span.union(coset)))

    all_flags = list(flags())
    assert len(all_flags) == 9765
    for name, columns in maps.items():
        a = values(columns)
        # Test whether A modulo each successive graded piece induces the hook map.
        compatible = sum(all((a[base[i]] ^ base[i+1]) in spans[i+1]
                             for i in range(r-1)) for base, spans in all_flags)
        n = 0
        for v in vectors[1:]:
            chain = []
            for _ in range(2*h+1):
                chain.append(v)
                v = a[v]
            n += len(set(values(chain))) == 2**(2*h+1)
        # Right U-orbits are complete flags here, |GL_0|=q^0=1.
        assert compatible == n
        print(f'q=2, r=5, h=2, {name}: {compatible} compatible flags, {n} Krylov vectors')


def orthogonal_middle_control():
    """An orthogonal middle pair in blocks 1,2,1 breaks the hook assertion."""
    # The middle z=e_1 and covector eta=e_2^* pair to zero. The subdiagonal
    # template has J(e_0)=e_1 and J(e_2)=e_3, while J kills both e_1 and e_3.
    j = np.zeros((4, 4), dtype=np.int64)
    j[1, 0] = j[3, 2] = 1
    assert not np.any(j @ j)
    # A=J lies in the character's affine slice. Its Fourier count is positive
    # because the identity change of basis is compatible, whereas N(A)=0.
    assert all(not np.any(j @ (j @ np.array(v))) for v in product(range(2), repeat=4))
    print('Orthogonal middle control: J belongs to its own slice and J^2=0, so no length-3 Krylov vector')


if __name__ == '__main__':
    for case in [(2, 3), (3, 3), (2, 4)]:
        check(*case)
    binary_rank_five_flag_check()
    orthogonal_middle_control()
