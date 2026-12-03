"""Deterministic semantic and work-budget regression tests (standard library)."""
from __future__ import annotations
import random
from reference import Index, Root, Version, get, items, put, size


def avl(root: Root, lo: int, hi: int) -> tuple[int, int]:
    if root is None:
        return 0, 0
    assert lo <= root.key < hi and root.val != 0
    lh, ls = avl(root.left, lo, root.key)
    rh, rs = avl(root.right, root.key + 1, hi)
    assert abs(lh - rh) <= 1
    assert root.height == 1 + max(lh, rh)
    assert root.size == 1 + ls + rs
    return root.height, root.size


def state_check(ix: Index, v: Version, w: tuple[int, ...]) -> None:
    assert tuple(get(v.weights, k) for k in range(ix.d)) == w
    assert v.base.ready and 0 <= v.phase < ix.epoch
    assert size(v.since_base) <= min(ix.d, ix.epoch + v.phase)
    assert size(v.recent) <= v.phase
    for root in (v.weights, v.since_base, v.recent):
        avl(root, 0, ix.d)
    for k in range(ix.d):
        assert get(v.since_base, k) == w[k] - get(v.base.snapshot, k)
        assert get(v.recent, k) == w[k] - get(v.active.snapshot, k)
    assert v.active.ready or v.active.done_steps >= min(v.active.total_steps, v.phase * ix.budget)


def naive(ix: Index, w: tuple[int, ...], i: int, j: int) -> int:
    return sum(ix.x[i][k] * w[k] * ix.y[k][j] for k in range(ix.d))


def random_branching() -> None:
    rng = random.Random(20261203)
    updates = queries = diffs = noops = replacements = 0
    for d in (1, 2, 3, 5, 8, 13, 24):
        n = 5
        x = [[rng.randint(-9, 9) for _ in range(d)] for _ in range(n)]
        y = [[rng.randint(-9, 9) for _ in range(n)] for _ in range(d)]
        for epoch in sorted(set((1, min(2, d), min(4, d), d))):
            initial = tuple(rng.randint(-5, 5) for _ in range(d))
            ix = Index(x, y, initial, epoch)
            versions: list[tuple[Version, tuple[int, ...]]] = [(ix.root, initial)]
            for step in range(350):
                # Long spines, arbitrary old versions, and repeated siblings.
                p = len(versions) - 1 if step % 3 == 0 else rng.randrange(len(versions))
                v, old = versions[p]
                assert ix.fork(v) is v
                if step % 97 == 0:
                    w = tuple(rng.randint(-8, 8) for _ in range(d))
                    u = ix.replace(w)
                    replacements += 1
                else:
                    k = rng.randrange(d)
                    z = old[k] if step % 11 == 0 else rng.randint(-8, 8)
                    w = old[:k] + (z,) + old[k + 1:]
                    before = ix.work
                    u = ix.update(v, k, z)
                    spent = ix.work - before
                    assert 0 <= spent <= ix.budget
                    if w == old:
                        assert u is v and spent == 0
                        noops += 1
                    else:
                        updates += 1
                    state_check(ix, v, old)  # Parent is still valid.
                state_check(ix, u, w)
                versions.append((u, w))
                for _ in range(5):
                    a, wa = rng.choice(versions)
                    b, wb = rng.choice(versions)
                    i, j = rng.randrange(n), rng.randrange(n)
                    before = ix.work
                    assert ix.query(a, i, j) == naive(ix, wa, i, j)
                    assert ix.difference(a, b, i, j) == naive(ix, wb, i, j) - naive(ix, wa, i, j)
                    assert ix.work == before  # Read-only queries never advance a job.
                    queries += 1
                    diffs += 1
            for a, wa in versions:
                state_check(ix, a, wa)
                for i in range(n):
                    for j in range(n):
                        assert ix.query(a, i, j) == naive(ix, wa, i, j)
                        queries += 1
    print(f'Random branching: {updates} effective updates, {noops} no-ops, {replacements} replacements; '
          f'{queries} entry queries and {diffs} difference queries checked.')


def sibling_replay() -> None:
    n, d, epoch = 7, 12, 6
    x = [[i + k + 1 for k in range(d)] for i in range(n)]
    y = [[k + j + 2 for j in range(n)] for k in range(d)]
    ix = Index(x, y, [0] * d, epoch)
    p = ix.root
    for k in range(epoch):
        p = ix.update(p, k, k + 1)
    assert p.phase == 0 and not p.active.ready
    w = tuple(get(p.weights, k) for k in range(d))
    job = p.active
    start = ix.work
    children = [ix.update(p, 0, 100 + a) for a in range(80)]
    assert all(c.active is job for c in children)
    assert job.ready and ix.work - start == job.total_steps
    # The old version's query may use the completed cache, but its semantics do not change.
    assert ix.query(p, 2, 3) == naive(ix, w, 2, 3)
    for a, v in enumerate(children):
        state_check(ix, v, (100 + a,) + w[1:])
    # Replay a parent just before publication; each child sees the same ready base.
    near = children[0]
    for k in range(1, epoch - 1):
        near = ix.update(near, k, 50 + k)
    assert near.phase == epoch - 1 and near.active.ready
    work = ix.work
    siblings = [ix.update(near, epoch, 300 + a) for a in range(60)]
    assert ix.work == work and all(c.base is job and c.phase == 0 for c in siblings)
    assert len({id(c.active) for c in siblings}) == len(siblings)
    # No future construction was executed at job creation.
    assert all(c.active.done_steps == 0 for c in siblings)
    print(f'Sibling replay: 80 children shared exactly {job.total_steps} build steps; '
          '60 boundary children created distinct zero-work jobs.')


def cancellation_and_avl() -> None:
    rng = random.Random(17)
    r: Root = None
    truth: dict[int, int] = {}
    roots = []
    for _ in range(10000):
        k, v = rng.randrange(129), rng.randrange(-2, 3)
        roots.append((r, dict(truth)))
        r = put(r, k, v)
        if v:
            truth[k] = v
        else:
            truth.pop(k, None)
        avl(r, 0, 129)
        assert dict(items(r)) == truth
    for r, dct in roots[::103]:
        avl(r, 0, 129)
        assert dict(items(r)) == dct
    ix = Index([[2, 3, 4, 5]], [[-1], [2], [-3], [4]], [1, 2, 3, 4], 4)
    a = ix.root
    b = ix.update(a, 2, 999)
    c = ix.update(b, 2, 3)
    assert size(c.since_base) == size(c.recent) == 0
    assert ix.query(c, 0, 0) == ix.query(a, 0, 0)
    assert ix.difference(a, c, 0, 0) == 0
    assert ix.update(c, 2, 3) is c
    other = Index([[1]], [[1]], [1], 1)
    try:
        ix.query(other.root, 0, 0)
    except ValueError:
        pass
    else:
        raise AssertionError('foreign version accepted')
    print('AVL: 10,000 edits and historical roots checked; cancellation and ownership checked.')


if __name__ == '__main__':
    random_branching()
    sibling_replay()
    cancellation_and_avl()
    print('PASS: exact semantics, branching, immutable net changes, and budget invariants.')
    print('NOTE: dense mock backend; no AF-F14 kernel or empirical asymptotic claim.')
