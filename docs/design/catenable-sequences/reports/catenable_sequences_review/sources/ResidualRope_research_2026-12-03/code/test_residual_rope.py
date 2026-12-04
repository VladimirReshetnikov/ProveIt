"""Independent executable checks for ResidualRope (standard library only).

The flat oracle below never calls the implementation's transducer functions.
These finite checks supplement, and do not replace, the proofs in the paper.
"""
from __future__ import annotations

import gc
import itertools
import json
import math
from pathlib import Path
import random
import time
import weakref

from residual_rope import Action, Arena, MARK, ResidualRope, tokenize, render_tokens

OUT = Path(__file__).resolve().parents[1] / "results"


def oracle(word, action):
    if action == Action.I:
        return list(word)
    if action == Action.Z:
        return []
    parity = 0
    answer = []
    for token in word:
        if token is MARK:
            parity ^= 1
        elif action == Action.A or parity == (action == Action.H):
            answer.append(token)
    return answer


def expected_composition(outer, inner):
    # Mathematical laws on marker-free outputs, independent of the stored table.
    if inner == Action.I:
        return outer
    if outer == Action.I:
        return inner
    if outer in (Action.Z, Action.H) or inner == Action.Z:
        return Action.Z
    return inner


def assert_images(rope, flat, validate=False):
    assert rope.length == len(flat)
    assert rope.to_list() == flat
    for action in Action:
        image = rope.transform(action)
        assert image.to_list() == oracle(flat, action), (flat, action)
        assert image.height <= 2 * math.ceil(math.log2(image.length + 2))
        assert image.reachable_counts()["max_root_length"] <= image.length
    if validate:
        rope.validate()


def exhaustive():
    counts = {"words": 0, "composition_checks": 0, "split_checks": 0,
              "split_image_checks": 0}
    arena = Arena()
    for n in range(7):
        for data in itertools.product(("a", "b", MARK), repeat=n):
            flat = list(data)
            rope = arena.from_tokens(flat)
            assert_images(rope, flat, validate=True)
            counts["words"] += 1
            for first in Action:
                for second in Action:
                    composed = expected_composition(second, first)
                    result = rope.transform(first).transform(second)
                    assert result is rope.transform(composed)
                    assert result.to_list() == oracle(oracle(flat, first), second)
                    counts["composition_checks"] += 1
            for k in range(n + 1):
                left, right = rope.split(k)
                assert_images(left, flat[:k])
                assert_images(right, flat[k:])
                assert_images(left.concat(right), flat)
                counts["split_checks"] += 1
                counts["split_image_checks"] += 15
    return counts


def branching(steps=16000, seed=20261203):
    rng = random.Random(seed)
    arena = Arena()
    versions = [(arena.from_tokens(()), [])]
    counts = {"operations": steps, "seed": seed, "historical_checks": 0,
              "max_length": 0, "by_operation": {}}
    for step in range(steps):
        source, flat = rng.choice(versions)
        op = rng.randrange(9)
        if len(flat) > 384:
            op = rng.choice((1, 3, 4, 5))
        counts["by_operation"][str(op)] = counts["by_operation"].get(str(op), 0) + 1
        if op == 0:
            k = rng.randrange(len(flat) + 1)
            insert = [rng.choice(("x", "y", "z", MARK)) for _ in range(rng.randrange(1, 6))]
            result = source.insert(k, insert)
            expected = flat[:k] + insert + flat[k:]
        elif op == 1:
            action = rng.choice(list(Action))
            result = source.transform(action)
            expected = oracle(flat, action)
        elif op == 2 and flat:
            k = rng.randrange(len(flat))
            token = rng.choice(("x", "y", "z", MARK))
            result = source.replace(k, token)
            expected = flat[:k] + [token] + flat[k + 1:]
        elif op == 3:
            a, b = sorted((rng.randrange(len(flat) + 1), rng.randrange(len(flat) + 1)))
            result = source.delete(a, b)
            expected = flat[:a] + flat[b:]
        elif op == 4:
            k = rng.randrange(len(flat) + 1)
            left, right = source.split(k)
            assert_images(left, flat[:k])
            assert_images(right, flat[k:])
            if rng.randrange(2):
                result, expected = left, flat[:k]
            else:
                result, expected = right, flat[k:]
        elif op == 5:
            a, b = sorted((rng.randrange(len(flat) + 1), rng.randrange(len(flat) + 1)))
            action = rng.choice(list(Action))
            result = source.range_transform(a, b, action)
            expected = flat[:a] + oracle(flat[a:b], action) + flat[b:]
        elif op == 6:
            other, other_flat = rng.choice(versions)
            if len(flat) + len(other_flat) > 512:
                other, other_flat = versions[0]
            result = source.concat(other)
            expected = flat + other_flat
        elif op == 7:
            result = source.insert(0, (MARK,))
            expected = [MARK] + flat
        else:
            result = source.concat(source)
            expected = flat + flat
        assert_images(result, expected, validate=(step % 53 == 0))
        if expected:
            k = rng.randrange(len(expected))
            assert result.get(k) is expected[k]
        # Keep early and recent branches alive. Choose sources from all retained roots.
        versions.append((result, expected))
        if len(versions) > 1800:
            del versions[rng.randrange(20, 1200)]
        counts["max_length"] = max(counts["max_length"], len(expected))
        if step % 17 == 0:
            old, old_flat = rng.choice(versions)
            assert_images(old, old_flat, validate=True)
            counts["historical_checks"] += 1
    for rope, flat in versions:
        assert_images(rope, flat)
    counts["final_retained_versions"] = len(versions)
    counts["allocations"] = arena.stats.snapshot()
    return counts


def erasure_and_lifetimes():
    class Payload:
        def __init__(self, value):
            self.value = value

    def make_case(action):
        arena = Arena()
        hidden = [Payload(i) for i in range(4096)]
        survivor = Payload("survivor")
        hidden_refs = [weakref.ref(x) for x in hidden]
        survivor_ref = weakref.ref(survivor)
        source = arena.from_tokens([MARK] + hidden + [MARK, survivor])
        arena.stats.reset()
        current = source.transform(action)
        measurement = arena.stats.snapshot()
        assert measurement["transform_calls"] == 1
        assert all(v == 0 for k, v in measurement.items() if k != "transform_calls")
        return current, hidden_refs, survivor_ref, measurement

    current, hidden_refs, survivor_ref, measurement = make_case(Action.O)
    gc.collect()
    assert all(ref() is None for ref in hidden_refs)
    assert survivor_ref() is current.get(0)
    assert current.length == current.height == 1
    reach = current.validate()
    assert reach["plain_leaves"] == 1
    # Editing the result uses fresh positions and fresh initial context.
    edited = current.insert(0, (MARK,))
    assert edited.transform(Action.O).length == 0
    assert edited.transform(Action.H).to_list() == current.to_list()
    empty, erased_refs, old_survivor, _ = make_case(Action.Z)
    gc.collect()
    assert all(ref() is None for ref in erased_refs)
    assert old_survivor() is None
    assert empty.validate()["plain_nodes"] == 0
    return {"hidden_payloads_collected": 8192, "survivor_collected_by_empty": True,
            "one_element_height": current.height, "transform_counters": measurement,
            "one_element_reachable": reach}


def compressed_stress():
    arena = Arena()
    source = arena.from_tokens(("x",))
    for _ in range(80):
        source = source.concat(source)
    assert source.length == 2 ** 80
    assert source.get(2 ** 79 + 7) == "x"
    assert source.validate()["plain_nodes"] < 2000
    arena.stats.reset()
    empty = source.transform(Action.H)
    assert empty.length == 0
    assert arena.stats.node_allocations == 0
    assert empty.validate()["plain_nodes"] == 0
    left, right = source.split(2 ** 78 + 31)
    assert left.length + right.length == source.length
    assert left.get(left.length - 1) == right.get(0) == "x"
    left.validate()
    right.validate()
    return {"logical_length": str(source.length), "height": source.height,
            "reachable_plain_nodes": source.reachable_counts()["plain_nodes"]}


def family_extension():
    # An independent three-mode selector verifies the generic bundle machinery.
    class CyclicFamily:
        names = ("I", "Z", "A", "P0", "P1", "P2")
        identity = 0

        def compose(self, outer, inner):
            if inner == 0:
                return outer
            if outer == 0:
                return inner
            if inner == 1 or outer in (1, 4, 5):
                return 1
            return inner

        def step(self, action, token):
            if token is MARK:
                if action == 0:
                    return (token,), 0
                if action >= 3:
                    return (), 3 + ((action - 3 + 1) % 3)
                return (), action
            return ((token,) if action in (0, 2, 3) else ()), action

    def direct(word, action):
        if action == 0:
            return list(word)
        if action == 1:
            return []
        state = action - 3
        result = []
        for token in word:
            if token is MARK:
                state = (state + 1) % 3
            elif action == 2 or state == 0:
                result.append(token)
        return result

    rng = random.Random(31337)
    arena = Arena(CyclicFamily())
    checks = 0
    for _ in range(240):
        flat = [rng.choice(("a", "b", MARK)) for _ in range(rng.randrange(50))]
        rope = arena.from_tokens(flat)
        for a in range(6):
            view = rope.transform(a)
            expected = direct(flat, a)
            assert view.to_list() == expected
            k = rng.randrange(len(expected) + 1)
            left, right = view.split(k)
            for b in range(6):
                assert left.transform(b).to_list() == direct(expected[:k], b)
                assert right.transform(b).to_list() == direct(expected[k:], b)
                checks += 2
            left.concat(right).validate()
    return {"mode_states": 3, "actions": 6, "suffix_image_checks": checks}


def edge_cases():
    arena = Arena()
    x = arena.from_tokens(tokenize("ab|cde|fg"))
    y = x.transform(Action.H)
    assert render_tokens(y) == "cde"
    assert render_tokens(y.insert(1, tokenize("|X|"))) == "c|X|de"
    assert render_tokens(y.insert(1, tokenize("|X|")).transform(Action.O)) == "cde"
    assert render_tokens(x) == "ab|cde|fg"
    invalid = [lambda: x.get(-1), lambda: x.get(x.length), lambda: x.split(-1),
               lambda: x.split(x.length + 1), lambda: x.delete(5, 3),
               lambda: x.transform(99), lambda: x.replace(x.length, "x")]
    for call in invalid:
        try:
            call()
        except (ValueError, IndexError):
            pass
        else:
            raise AssertionError("An invalid argument was accepted")
        assert render_tokens(x) == "ab|cde|fg"
    # Equal family object, different arenas, and marker-free arbitrary tokens.
    other = ResidualRope.from_tokens((1, 2, 3))
    combined = x.concat(other)
    assert_images(combined, x.to_list() + [1, 2, 3], validate=True)
    return {"invalid_arguments_checked": len(invalid), "cross_arena_concat": True}


def main():
    start = time.perf_counter()
    result = {"status": "passed", "oracle": "independent flat parity scan"}
    for name, function in (("exhaustive", exhaustive), ("branching", branching),
                           ("erasure_and_lifetimes", erasure_and_lifetimes),
                           ("compressed_stress", compressed_stress),
                           ("family_extension", family_extension),
                           ("edge_cases", edge_cases)):
        result[name] = function()
        print(name + ": passed", flush=True)
    result["elapsed_seconds"] = round(time.perf_counter() - start, 3)
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / "verification.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "elapsed_seconds": result["elapsed_seconds"]}))


if __name__ == "__main__":
    main()
