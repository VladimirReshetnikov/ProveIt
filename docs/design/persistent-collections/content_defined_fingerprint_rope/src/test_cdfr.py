"""Exhaustive branching-persistence differential test suite for CDFR."""

from __future__ import annotations

import random
from typing import List, Tuple

from cdfr import ContentDefinedFingerprintRope
from cdfr_baselines import StandardPersistentRopeBaseline


def apply_diff_hunks(s1: str, s2: str, hunks: List[Tuple[Tuple[int, int], Tuple[int, int]]]) -> str:
    """Reconstruct s2 from s1 by applying the reported content_diff hunks;
    verifies that every non-hunk region is 100% identical between s1 and s2!
    """
    out: List[str] = []
    pos1 = 0
    pos2 = 0
    for (l1, r1), (l2, r2) in hunks:
        assert l1 >= pos1 and l2 >= pos2
        # Unchanged span between pos1..l1 and pos2..l2 MUST be identical!
        assert s1[pos1:l1] == s2[pos2:l2], f"unchanged span mismatch: {s1[pos1:l1]!r} != {s2[pos2:l2]!r}"
        out.append(s1[pos1:l1])
        out.append(s2[l2:r2])
        pos1 = r1
        pos2 = r2
    assert s1[pos1:] == s2[pos2:]
    out.append(s1[pos1:])
    return "".join(out)


def run_randomized_tests(num_ops: int = 2000, seed: int = 1337) -> None:
    rng = random.Random(seed)
    alphabet = "abcdefgh"
    versions: List[Tuple[ContentDefinedFingerprintRope, str]] = [
        (ContentDefinedFingerprintRope.empty(), ""),
        (ContentDefinedFingerprintRope.from_str("abacabadabacaba" * 4), "abacabadabacaba" * 4),
    ]

    for step in range(num_ops):
        vi = rng.randrange(len(versions))
        rope, ref = versions[vi]
        n = len(ref)
        assert len(rope) == n

        op = rng.choice([
            "insert", "delete", "concat", "split", "char_at",
            "equals", "compare", "lcp", "sub_eq", "palindrome", "diff",
        ])

        new_r = None
        new_s = None

        if op == "insert" and n < 800:
            idx = rng.randint(0, n)
            frag = "".join(rng.choice(alphabet) for _ in range(rng.randint(1, 25)))
            new_r = rope.insert(idx, frag)
            new_s = ref[:idx] + frag + ref[idx:]
        elif op == "delete" and n > 0:
            l = rng.randint(0, n - 1)
            r = rng.randint(l + 1, min(n, l + 40))
            new_r = rope.delete(l, r)
            new_s = ref[:l] + ref[r:]
        elif op == "concat":
            oi = rng.randrange(len(versions))
            orope, oref = versions[oi]
            if n + len(oref) <= 900:
                new_r = rope.concat(orope)
                new_s = ref + oref
        elif op == "split":
            idx = rng.randint(0, n)
            lr, rr = rope.split(idx)
            assert lr.to_str() == ref[:idx]
            assert rr.to_str() == ref[idx:]
            new_r, new_s = (lr, ref[:idx]) if rng.random() < 0.5 else (rr, ref[idx:])
        elif op == "char_at" and n > 0:
            idx = rng.randrange(n)
            assert rope.char_at(idx) == ref[idx]
        elif op == "equals":
            # Build same string via DIFFERENT split/concat history to test shape independence!
            if n >= 2:
                k = rng.randint(1, n - 1)
                rebuilt = ContentDefinedFingerprintRope.from_str(ref[:k]).concat(
                    ContentDefinedFingerprintRope.from_str(ref[k:])
                )
                assert rope.equals(rebuilt)
                assert rope.compare(rebuilt) == 0
                assert rope.first_diff(rebuilt) is None
            oi = rng.randrange(len(versions))
            orope, oref = versions[oi]
            assert rope.equals(orope) == (ref == oref)
        elif op == "compare":
            oi = rng.randrange(len(versions))
            orope, oref = versions[oi]
            exp = -1 if ref < oref else (1 if ref > oref else 0)
            assert rope.compare(orope) == exp, f"step {step}: compare mismatch"
        elif op == "lcp":
            oi = rng.randrange(len(versions))
            orope, oref = versions[oi]
            off1 = rng.randint(0, n)
            off2 = rng.randint(0, len(oref))
            got = rope.lcp(orope, off1, off2)
            lim = min(n - off1, len(oref) - off2)
            exp = 0
            while exp < lim and ref[off1 + exp] == oref[off2 + exp]:
                exp += 1
            assert got == exp, f"step {step}: lcp mismatch {got} != {exp}"
        elif op == "sub_eq" and n > 0:
            l1 = rng.randint(0, n - 1)
            length = rng.randint(1, min(30, n - l1))
            oi = rng.randrange(len(versions))
            orope, oref = versions[oi]
            if len(oref) >= length:
                l2 = rng.randint(0, len(oref) - length)
                assert rope.substring_equals(l1, orope, l2, length) == (
                    ref[l1:l1 + length] == oref[l2:l2 + length]
                )
        elif op == "palindrome" and n > 0:
            l = rng.randint(0, n - 1)
            r = rng.randint(l + 1, n)
            sub = ref[l:r]
            assert rope.is_palindrome(l, r) == (sub == sub[::-1])
        elif op == "diff":
            oi = rng.randrange(len(versions))
            orope, oref = versions[oi]
            hunks = rope.content_diff(orope)
            reconstructed = apply_diff_hunks(ref, oref, hunks)
            assert reconstructed == oref

        if new_r is not None and new_s is not None:
            assert rope.to_str() == ref  # immutability check
            assert new_r.to_str() == new_s
            if len(versions) < 35:
                versions.append((new_r, new_s))
            else:
                versions[rng.randrange(2, len(versions))] = (new_r, new_s)

    # Periodic adversarial stress test ("a" * 5000): verify strict O(log n) height!
    periodic = ContentDefinedFingerprintRope.from_str("a" * 5000)
    assert periodic.height() <= 8, f"periodic height too large: {periodic.height()}"
    p2 = periodic.insert(0, "a").delete(2500, 2501)
    assert periodic.equals(p2)
    assert p2.is_palindrome(0, len(p2))

    # Shift-invariant diff stress test: 10,000-char doc + prepend at 0 + edit at 5,000
    doc1_s = "".join(rng.choice("abcdefghijklmnopqrstuvwxyz \n") for _ in range(10000))
    r1 = ContentDefinedFingerprintRope.from_str(doc1_s)
    r2 = r1.insert(0, "HEADER: ").insert(5008, " [EDITED] ")
    hunks = r1.content_diff(r2)
    assert apply_diff_hunks(doc1_s, r2.to_str(), hunks) == r2.to_str()
    assert len(hunks) <= 4, f"expected compact shift-invariant diff, got {len(hunks)} hunks"

    print(f"PASS [CDFR]: {num_ops} randomized branching ops + periodic + shift-invariant diff verified.")


if __name__ == "__main__":
    run_randomized_tests()
    print("ALL CDFR TESTS PASSED!")
