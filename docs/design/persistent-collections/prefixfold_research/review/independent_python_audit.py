"""Independent semantic/structure audit. Run from any working directory.

This complements the main test suite; it does not constitute formal verification.
"""
from collections import Counter
import json
from pathlib import Path
import random
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "python"))
from prefixfold import PrefixFold

checks = 0


def audit(version, expected):
    global checks
    assert list(version.values()) == sorted(expected)
    assert version.size == len(expected)
    actual = Counter()
    stack = [version.root] if version.root else []
    while stack:
        handle = stack.pop()
        split, _, left, right = version.manager._expose(handle)
        if split >= 0:
            assert left is not None and right is not None
            lrep = version.manager._rep(left)
            rrep = version.manager._rep(right)
            assert version.manager.width - (lrep ^ rrep).bit_length() == split
            assert version.manager._bit(lrep, split) == 0
            assert version.manager._bit(rrep, split) == 1
            actual[split] += 1
            stack.extend([left, right])

    def histogram(tree):
        if tree is None:
            return Counter(), 0
        left, lh = histogram(tree.left)
        right, rh = histogram(tree.right)
        assert abs(lh - rh) <= 1 and tree.height == max(lh, rh) + 1
        out = left + right
        out[tree.depth] += tree.multiplicity
        assert tree.total == sum(out.values()) and tree.distinct == len(out)
        assert tree.minimum == min(out) and tree.maximum == max(out)
        return out, tree.height

    stored, _ = histogram(version.profile)
    assert actual == stored
    checks += 1


def main():
    started = time.perf_counter()
    # Exhaustive nonzero-offset transforms followed by both point-update types.
    for subset in range(256):
        manager = PrefixFold(3)
        keys = {x for x in range(8) if (subset >> x) & 1}
        version = manager.empty
        for x in keys:
            version = version.add(x)
        for keep in range(4):
            for constant in range(1, 8):
                projected = version.transform(keep, constant)
                target = {(x & manager.mask(keep)) ^ constant for x in keys}
                for x in range(8):
                    audit(projected.add(x), target | {x})
                    audit(projected.discard(x), target - {x})
        audit(version, keys)

    rng = random.Random(0xA11D17)
    operations = 0
    for width in (5, 17, 65, 257):
        manager = PrefixFold(width)
        versions = [(manager.empty, set())]
        for step in range(3000):
            old, keys = versions[-1] if step % 4 else rng.choice(versions)
            key = rng.getrandbits(width)
            operation = rng.randrange(5)
            if operation < 2:
                version, target = old.add(key), keys | {key}
            elif operation == 2:
                if keys and rng.randrange(2):
                    key = rng.choice(tuple(keys))
                version, target = old.discard(key), keys - {key}
            else:
                keep, constant = rng.randrange(width + 1), rng.getrandbits(width)
                version = old.transform(keep, constant)
                target = {(x & manager.mask(keep)) ^ constant for x in keys}
            audit(version, target)
            versions.append((version, target))
            operations += 1
            if step % 101 == 0:
                ancestor, truth = rng.choice(versions)
                audit(ancestor, truth)

    report = {
        "status": "pass",
        "independent_version_and_structure_checks": checks,
        "mixed_deep_history_operations": operations,
        "elapsed_seconds": time.perf_counter() - started,
        "scope": "Python semantic oracle, exposed Patricia split invariant, AVL metadata, immutable historical versions; not formal verification",
    }
    (HERE / "independent_python_audit.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
