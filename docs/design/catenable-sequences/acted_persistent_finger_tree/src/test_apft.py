"""Exhaustive differential & persistence test suite for ActedPersistentFingerTree."""

from __future__ import annotations

import random
from typing import List, Tuple

from apft import (
    ActedMonoid,
    ActedPersistentFingerTree,
    IntAffineAssignSumMinMaxAlgebra,
    MonotoneClampMinMaxAlgebra,
    PolynomialHashAlgebra,
)
from baselines import PersistentImplicitAVL


def naive_measure(alg: ActedMonoid, seq: List) -> object:
    acc = alg.empty_measure()
    for x in seq:
        acc = alg.combine(acc, alg.measure_elem(x))
    return acc


def run_randomized_differential_test(
    name: str,
    alg: ActedMonoid,
    rand_elem,
    rand_action,
    num_ops: int = 2500,
    seed: int = 42,
) -> None:
    rng = random.Random(seed)
    # Pool of persistent versions: list of (apft, avl, naive_list)
    versions: List[Tuple[ActedPersistentFingerTree, PersistentImplicitAVL, List]] = [
        (ActedPersistentFingerTree.empty(alg), PersistentImplicitAVL.empty(alg), [])
    ]

    for step in range(num_ops):
        # Pick a random historical version to test full branching persistence!
        ver_idx = rng.randrange(len(versions))
        tree, avl, ref = versions[ver_idx]
        n = len(ref)
        assert len(tree) == n, f"[{name}] step {step}: len mismatch {len(tree)} != {n}"
        assert len(avl) == n

        op = rng.choice([
            "push_front", "push_back", "pop_front", "pop_back",
            "apply_all", "reverse", "apply_range", "reverse_range",
            "concat", "split_at", "get", "set", "query_range",
            "peek", "measure",
        ])

        new_tree = None
        new_avl = None
        new_ref = None

        if op == "push_front":
            x = rand_elem(rng)
            new_tree = tree.push_front(x)
            new_avl = avl.push_front(x)
            new_ref = [x] + ref
        elif op == "push_back":
            x = rand_elem(rng)
            new_tree = tree.push_back(x)
            new_avl = avl.push_back(x)
            new_ref = ref + [x]
        elif op == "pop_front" and n > 0:
            x, new_tree = tree.pop_front()
            x2, new_avl = avl.pop_front()
            assert x == ref[0] and x2 == ref[0], f"[{name}] pop_front mismatch"
            new_ref = ref[1:]
        elif op == "pop_back" and n > 0:
            new_tree, x = tree.pop_back()
            new_avl, x2 = avl.pop_back()
            assert x == ref[-1] and x2 == ref[-1], f"[{name}] pop_back mismatch"
            new_ref = ref[:-1]
        elif op == "apply_all":
            act = rand_action(rng)
            new_tree = tree.apply_all(act)
            new_avl = avl.apply_all(act)
            new_ref = [alg.act_elem(act, v) for v in ref]
        elif op == "reverse":
            new_tree = tree.reverse()
            new_avl = avl.reverse()
            new_ref = list(reversed(ref))
        elif op == "apply_range" and n > 0:
            l = rng.randint(0, n)
            r = rng.randint(l, n)
            act = rand_action(rng)
            new_tree = tree.apply_range(l, r, act)
            new_avl = avl.apply_range(l, r, act)
            new_ref = ref[:l] + [alg.act_elem(act, v) for v in ref[l:r]] + ref[r:]
        elif op == "reverse_range" and n > 0:
            l = rng.randint(0, n)
            r = rng.randint(l, n)
            new_tree = tree.reverse_range(l, r)
            # Replicate reverse_range on AVL via split/reverse/concat
            # (we verify against ref directly)
            new_ref = ref[:l] + list(reversed(ref[l:r])) + ref[r:]
            new_avl = PersistentImplicitAVL.from_iterable(alg, new_ref)
        elif op == "concat":
            other_idx = rng.randrange(len(versions))
            otree, oavl, oref = versions[other_idx]
            if len(ref) + len(oref) <= 600:
                new_tree = tree.concat(otree)
                new_avl = avl.concat(oavl)
                new_ref = ref + oref
        elif op == "split_at":
            idx = rng.randint(0, n)
            lt, rt = tree.split_at(idx)
            assert lt.to_list() == ref[:idx], f"[{name}] split_at left mismatch"
            assert rt.to_list() == ref[idx:], f"[{name}] split_at right mismatch"
            assert lt.measure_all() == naive_measure(alg, ref[:idx])
            assert rt.measure_all() == naive_measure(alg, ref[idx:])
            new_tree = lt if rng.random() < 0.5 else rt
            new_ref = ref[:idx] if new_tree is lt else ref[idx:]
            new_avl = PersistentImplicitAVL.from_iterable(alg, new_ref)
        elif op == "get" and n > 0:
            idx = rng.randrange(n)
            assert tree.get(idx) == ref[idx], f"[{name}] get mismatch at {idx}"
            assert avl.get(idx) == ref[idx]
        elif op == "set" and n > 0:
            idx = rng.randrange(n)
            x = rand_elem(rng)
            new_tree = tree.set(idx, x)
            new_ref = ref[:idx] + [x] + ref[idx + 1:]
            new_avl = PersistentImplicitAVL.from_iterable(alg, new_ref)
        elif op == "query_range":
            l = rng.randint(0, n)
            r = rng.randint(l, n)
            got = tree.query_range(l, r)
            exp = naive_measure(alg, ref[l:r])
            assert got == exp, f"[{name}] query_range[{l}:{r}] mismatch: {got} != {exp}"
            assert avl.query_range(l, r) == exp
            fwd, bwd = tree.query_range_dual(l, r)
            assert fwd == exp
            assert bwd == naive_measure(alg, list(reversed(ref[l:r])))
        elif op == "peek" and n > 0:
            assert tree.peek_front() == ref[0]
            assert tree.peek_back() == ref[-1]
        elif op == "measure":
            assert tree.measure_all() == naive_measure(alg, ref)
            assert tree.measure_all_reverse() == naive_measure(alg, list(reversed(ref)))
            assert avl.measure_all() == naive_measure(alg, ref)

        if new_tree is not None and new_ref is not None and new_avl is not None:
            # Verify full immutability: old version unchanged!
            assert tree.measure_all() == naive_measure(alg, ref)
            # Verify new version measure!
            assert new_tree.measure_all() == naive_measure(alg, new_ref), (
                f"[{name}] step {step} ({op}): measure mismatch {new_tree.measure_all()} != {naive_measure(alg, new_ref)}"
            )
            assert new_tree.measure_all_reverse() == naive_measure(alg, list(reversed(new_ref)))
            if len(versions) < 40:
                versions.append((new_tree, new_avl, new_ref))
            else:
                versions[rng.randrange(1, len(versions))] = (new_tree, new_avl, new_ref)

    # Final exhaustive verification of ALL retained persistent branches!
    for i, (tree, avl, ref) in enumerate(versions):
        assert tree.to_list() == ref, f"[{name}] final version {i} content mismatch"
        assert tree.measure_all() == naive_measure(alg, ref)
        assert tree.measure_all_reverse() == naive_measure(alg, list(reversed(ref)))
        for idx in range(len(ref)):
            assert tree.get(idx) == ref[idx]
    print(f"PASS [{name}]: {num_ops} randomized branching ops across {len(versions)} live snapshots verified.")


def test_split_by_predicate_and_palindromes() -> None:
    # 1. Test split_by_predicate on prefix sums (monotone with positive elements)
    alg = IntAffineAssignSumMinMaxAlgebra()
    t = ActedPersistentFingerTree.from_iterable(alg, [2, 3, 5, 7, 11, 13])
    # Apply range multiply * 2 on [1, 5) -> [2, 6, 10, 14, 22, 13], prefix sums: 2, 8, 18, 32, 54, 67
    t2 = t.apply_range(1, 5, (2, 0))
    l, r = t2.split_by_predicate(lambda m: m[0] >= 20)
    assert l.to_list() == [2, 6, 10]
    assert r.to_list() == [14, 22, 13]

    # 2. Test O(log n) palindrome detection via PolynomialHashAlgebra after range_assign + reverse_range
    halg = PolynomialHashAlgebra()
    s = ActedPersistentFingerTree.from_iterable(halg, [ord(c) for c in "abacabadabacaba"])
    f, b = s.query_range_dual(0, len(s))
    assert f == b  # full string is palindrome
    s2 = s.apply_range(3, 12, (0, ord("z")))  # "abazzzzzzzzzaba" -> still palindrome!
    f2, b2 = s2.query_range_dual(0, len(s2))
    assert f2 == b2
    s3 = s2.set(0, ord("x"))  # "xbazzzzzzzzzaba" -> not palindrome
    f3, b3 = s3.query_range_dual(0, len(s3))
    assert f3 != b3
    # Inner [3, 12) is still palindrome
    f4, b4 = s3.query_range_dual(3, 12)
    assert f4 == b4
    print("PASS [split_by_predicate & palindrome_hash]: verified.")


def main() -> None:
    # 1. Exact integer affine + non-invertible range-assign (scale=0) + sign-flip (scale<0)
    run_randomized_differential_test(
        "IntAffine+Assign",
        IntAffineAssignSumMinMaxAlgebra(),
        rand_elem=lambda r: r.randint(-50, 50),
        rand_action=lambda r: (r.choice([-2, -1, 0, 0, 1, 2]), r.randint(-20, 20)),
        num_ops=3000,
        seed=101,
    )

    # 2. Non-invertible monotone clamping with (min, max)
    run_randomized_differential_test(
        "MonotoneClamp",
        MonotoneClampMinMaxAlgebra(),
        rand_elem=lambda r: float(r.randint(-100, 100)),
        rand_action=lambda r: (
            (float(a), float(b)) if (a := r.randint(-80, 80)) <= (b := r.randint(-80, 80)) else (float(b), float(a))
        ),
        num_ops=3000,
        seed=202,
    )

    # 3. Non-commutative polynomial rolling hash with non-invertible assign & reversal
    run_randomized_differential_test(
        "NonCommPolyHash",
        PolynomialHashAlgebra(),
        rand_elem=lambda r: r.randint(1, 255),
        rand_action=lambda r: (r.choice([0, 0, 1, 3]), r.randint(0, 100)),
        num_ops=3000,
        seed=303,
    )

    test_split_by_predicate_and_palindromes()
    print("ALL TESTS PASSED!")


if __name__ == "__main__":
    main()
