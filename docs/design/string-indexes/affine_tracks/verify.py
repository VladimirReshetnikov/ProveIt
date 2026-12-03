"""Independent finite-field, edit-history and boundary-repair checks (Python 3)."""

from collections import Counter
from itertools import product
from random import Random

from affine_rope import AffineRope


def rref(rows, p):
    """Canonical basis of a row space; used only by the test oracle."""
    work = [[x % p for x in row] for row in rows]
    if not work:
        return ()
    k = 0
    for j in range(len(work[0])):
        pivot = next((i for i in range(k, len(work)) if work[i][j]), None)
        if pivot is None:
            continue
        work[pivot], work[k] = work[k], work[pivot]
        inv = pow(work[k][j], -1, p)
        work[k] = [inv*x % p for x in work[k]]
        for i in range(len(work)):
            if i != k and work[i][j]:
                factor = work[i][j]
                work[i] = [(a - factor*b) % p for a, b in zip(work[i], work[k])]
        k += 1
        if k == len(work):
            break
    return tuple(map(tuple, work[:k]))


def shape(points, p):
    """Row space of the homogeneous coordinate matrix, with columns in order."""
    return rref(zip(*(tuple(x) + (1,) for x in points)), p)


def oracle_lcp(a, b, p):
    for k in range(1, min(len(a), len(b))+1):
        if shape(a[:k], p) != shape(b[:k], p):
            return k - 1
    return min(len(a), len(b))


def literal_tokens(points, p):
    """Construct each token afresh from all earlier points, ignoring tree structure."""
    homogeneous = [tuple(row)+(1,) for row in points]
    out = []
    for i, point in enumerate(homogeneous):
        indices, vectors = [], []
        for j in reversed(range(i)):
            candidate = vectors + [homogeneous[j]]
            if len(rref(candidate, p)) > len(vectors):
                indices.append(j)
                vectors.append(homogeneous[j])
        equations = list(zip(*(vectors + [point])))
        reduced = rref(equations, p)
        if len(reduced) > len(vectors):
            out.append(None)
        else:
            out.append(tuple((i-j, row[-1]) for j, row in zip(indices, reduced) if row[-1]))
    return out


def transform_point(point, a, b, p):
    return tuple((sum(s*t for s, t in zip(row, point))+off) % p
                 for row, off in zip(a, b))


def affine_group(d, p):
    """All affine permutations by exhaustive table enumeration, without rank tests."""
    points = tuple(product(range(p), repeat=d))
    maps = []
    for entries in product(range(p), repeat=d*d):
        matrix = tuple(entries[i:i+d] for i in range(0, d*d, d))
        for b in points:
            table = {x: transform_point(x, matrix, b, p) for x in points}
            if len(set(table.values())) == len(points):
                maps.append(table)
    return maps


def exhaustive(d, p, max_len, counts):
    pts = tuple(product(range(p), repeat=d))
    maps = affine_group(d, p)
    assert len(maps) == p**d * prod_integer(p**d-p**k for k in range(d))
    for n in range(max_len+1):
        reps = {}
        token_to_orbit = {}
        for seq in product(pts, repeat=n):
            # Group action oracle never builds a basis or a coefficient token.
            canonical = min(tuple(f[x] for x in seq) for f in maps)
            rope = AffineRope(seq, d=d, p=p)
            code = tuple(rope.tokens())
            assert token_to_orbit.setdefault(code, canonical) == canonical
            if canonical in reps:
                previous_code, previous_rope = reps[canonical]
                assert code == previous_code and rope.equivalent(previous_rope)
            else:
                reps[canonical] = (code, rope)
            assert list(code) == literal_tokens(seq, p)
            counts["exhaustive words"] += 1
            for cut in range(n+1):
                u, v = rope.split(cut)
                assert u.points() == list(seq[:cut]) and v.points() == list(seq[cut:])
                t, z = list(u.tokens()), list(v.tokens())
                assert t == list(code[:cut]) and z == literal_tokens(seq[cut:], p)
                assert u.concat(v).tokens() == list(code)
                changed = sum(left != right for left, right in zip(z, code[cut:]))
                intersection = (len(shape(seq[:cut], p)) + len(shape(seq[cut:], p))
                                - len(shape(seq, p)))
                assert changed == intersection <= d+1
                assert all(local is None or local == joined for local, joined in zip(z, code[cut:]))
                counts["exhaustive split boundaries"] += 1
        for key, (_, x) in reps.items():
            for other, (_, y) in reps.items():
                assert x.equivalent(y) == (key == other)
                assert x.lcp(y) == oracle_lcp(key, other, p)
                counts["ordered orbit representative pairs"] += 1


def prod_integer(items):
    res = 1
    for x in items:
        res *= x
    return res


def random_affinity(rng, d, p):
    while True:
        a = tuple(tuple(rng.randrange(p) for _ in range(d)) for _ in range(d))
        if len(rref(a, p)) == d:
            return a, tuple(rng.randrange(p) for _ in range(d))


def branching_edits(d, p, seed, steps, counts):
    rng = Random(seed)
    def make(count):
        pts = [tuple(rng.randrange(p) for _ in range(d)) for _ in range(count)]
        return AffineRope(pts, d=d, p=p), pts
    history = [make(k) for k in (0, 1, 4, 15, 23)]
    for step in range(steps):
        rope, ref = rng.choice(history)
        other, target = rng.choice(history)
        lo, hi = sorted(rng.randrange(len(ref)+1) for _ in range(2))
        if step % 6 == 0:
            lo, hi = 0, len(ref)
        kind = step % 5
        if kind == 0:
            a, b = random_affinity(rng, d, p)
            result = rope.transform(lo, hi, a, b)
            answer = ref[:lo] + [transform_point(x, a, b, p) for x in ref[lo:hi]] + ref[hi:]
        elif kind == 1:
            result, answer = rope.replace(lo, hi, other), ref[:lo]+target+ref[hi:]
        elif kind == 2:
            result, answer = rope.subrope(lo, hi), ref[lo:hi]
        elif kind == 3:
            result, answer = rope.concat(other), ref+target
        else:
            mid, end = rope.split(lo)
            result, answer = end.concat(mid), ref[lo:]+ref[:lo]
        assert len(result) == len(answer)
        assert result.points() == answer and result.tokens() == literal_tokens(answer, p)
        # Keep a bounded test working set by slicing unusually large results.
        if len(answer) > 42:
            result, answer = result.subrope(5, 39), answer[5:39]
        history.append((result, answer))
        spectator, old_values = rng.choice(history)
        assert spectator.points() == old_values
        assert spectator.tokens() == literal_tokens(old_values, p)
        assert result.equivalent(spectator) == (len(answer) == len(old_values) and
                                                shape(answer, p) == shape(old_values, p))
        assert result.lcp(spectator) == oracle_lcp(answer, old_values, p)
        counts["random branching operations"] += 1


def late_innovations(counts):
    # Every possible repair is attained, including one far from the join.
    d, p = 3, 7
    left = [(0,0,0), (1,0,0), (0,1,0), (0,0,1)]
    for gap in (1, 7, 61):
        right = [x for x in left for _ in range(gap)]
        x, y = (AffineRope(points, d=d, p=p) for points in (left, right))
        joined = x.concat(y)
        changed = [i for i, (a,b) in enumerate(zip(y.tokens(), joined.tokens()[len(x):])) if a != b]
        assert changed == [k*gap for k in range(d+1)]
        counts["late-innovation boundaries"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this verifier with Python assertions enabled.")
    counts = Counter()
    exhaustive(d=2, p=2, max_len=4, counts=counts)
    exhaustive(d=1, p=3, max_len=5, counts=counts)
    late_innovations(counts)
    for d, p in ((1,3), (2,5), (3,7), (4,101)):
        branching_edits(d, p, seed=20261203 + d, steps=180, counts=counts)
    for label, n in counts.items():
        print(f"{label}: {n}")
    print("All checks passed.")
