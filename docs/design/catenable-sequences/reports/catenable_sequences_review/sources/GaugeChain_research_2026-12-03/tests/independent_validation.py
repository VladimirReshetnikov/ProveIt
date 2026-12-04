"""Independent validation of GaugeChain against an eager leaf model.

Run: python3 tests/independent_validation.py
The matrix arithmetic and gauge evaluation below do not call implementation
algebra helpers. Deterministic seeds make every test reproducible.
"""
from __future__ import annotations
import json
import random
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from gauge_chain import Context, GaugeChain

METRICS = {
    "randomized_mutations": 0,
    "retained_version_checks": 0,
    "independent_range_checks": 0,
    "algebra_cases": 0,
    "long_history_actions": 0,
}


def norm(x, modulus):
    return x if modulus is None else x % modulus


def identity(m):
    return tuple(tuple(int(i == j) for j in range(m)) for i in range(m))


def mm(a, b, modulus):
    m = len(a)
    return tuple(tuple(norm(sum(a[i][k] * b[k][j] for k in range(m)), modulus)
                       for j in range(m)) for i in range(m))


def product(values, m, modulus):
    answer = identity(m)
    for value in values:
        answer = mm(answer, value, modulus)
    return answer


def mpow(a, n, modulus):
    result = identity(len(a))
    while n:
        if n & 1:
            result = mm(result, a, modulus)
        a = mm(a, a, modulus)
        n >>= 1
    return result


def eval_poly(coefficients, t, modulus):
    value = 0
    for c in reversed(coefficients):
        value = norm(value * t + c, modulus)
    return value


def eval_gauge(raw, t, m, modulus):
    return tuple(tuple(1 if i == j else
                       eval_poly(raw.get((i, j), (0,)), t, modulus) if i < j else 0
                       for j in range(m)) for i in range(m))


def unit_inverse(h, modulus):
    """Finite nilpotent sum, independent of implementation inversion."""
    m = len(h)
    nilpotent = tuple(tuple(norm(h[i][j] - int(i == j), modulus)
                           for j in range(m)) for i in range(m))
    power = identity(m)
    result = [list(row) for row in identity(m)]
    for exponent in range(1, m):
        power = mm(power, nilpotent, modulus)
        sign = -1 if exponent & 1 else 1
        for i in range(m):
            for j in range(m):
                result[i][j] = norm(result[i][j] + sign * power[i][j], modulus)
    return tuple(tuple(row) for row in result)


def eager_gauge(values, raw, m, modulus):
    return tuple(mm(mm(unit_inverse(eval_gauge(raw, i, m, modulus), modulus),
                            value, modulus),
                    eval_gauge(raw, i + 1, m, modulus), modulus)
                 for i, value in enumerate(values))


def random_matrix(rng, m, modulus, singular=False):
    rows = [[rng.randrange(-3, 4) for _ in range(m)] for _ in range(m)]
    if singular:
        rows[-1] = [0] * m
    return tuple(tuple(norm(v, modulus) for v in row) for row in rows)


def random_gauge(rng, m, r):
    return {(i, j): tuple(rng.randrange(-3, 4) for _ in range(r * (j - i) + 1))
            for i in range(m) for j in range(i + 1, m)}


class IndependentValidation(unittest.TestCase):
    def check_version(self, seq, expected, rng=None):
        ctx = seq.ctx if hasattr(seq, "ctx") else None
        # Tests supply the parameters independently, not by inspecting nodes.
        m = len(expected[0]) if expected else self.current_m
        modulus = self.current_modulus
        self.assertEqual(len(seq), len(expected))
        self.assertEqual(tuple(seq.to_list()), tuple(expected))
        self.assertEqual(seq.product, product(expected, m, modulus))
        seq.validate()
        METRICS["retained_version_checks"] += 1
        if expected:
            positions = {0, len(expected)-1, len(expected)//2}
            if rng is not None:
                positions.add(rng.randrange(len(expected)))
            for i in positions:
                self.assertEqual(seq.get(i), expected[i])
        ranges = {(0, 0), (0, len(expected)), (len(expected), len(expected))}
        if rng is not None:
            for _ in range(4):
                l = rng.randrange(len(expected)+1)
                u = rng.randrange(l, len(expected)+1)
                ranges.add((l, u))
        for l, u in ranges:
            self.assertEqual(seq.range_product(l, u), product(expected[l:u], m, modulus))
            METRICS["independent_range_checks"] += 1

    def test_polynomial_group_against_independent_matrices(self):
        rng = random.Random(0x61A6E)
        for modulus in (None, 2, 6, 101):
            for m in (2, 3, 4):
                for r in (0, 1, 2):
                    ctx = Context(m=m, r=r, modulus=modulus)
                    for _ in range(3):
                        raw_h = random_gauge(rng, m, r)
                        raw_k = random_gauge(rng, m, r)
                        h, k = ctx.gauge(raw_h), ctx.gauge(raw_k)
                        shift = rng.randrange(-5, 6)
                        for t in (-3, 0, 1, 7):
                            eh = eval_gauge(raw_h, t, m, modulus)
                            ek = eval_gauge(raw_k, t, m, modulus)
                            self.assertEqual(h.evaluate(t), eh)
                            self.assertEqual(h.inverse().evaluate(t), unit_inverse(eh, modulus))
                            self.assertEqual(h.compose(k).evaluate(t), mm(eh, ek, modulus))
                            self.assertEqual(h.shift(shift).evaluate(t),
                                             eval_gauge(raw_h, t+shift, m, modulus))
                            METRICS["algebra_cases"] += 1

    def test_noncommuting_actions_and_singular_factors(self):
        m, r, modulus = 3, 1, 101
        self.current_m, self.current_modulus = m, modulus
        ctx = Context(m=m, r=r, modulus=modulus)
        rng = random.Random(9123)
        values = tuple(random_matrix(rng, m, modulus, singular=True) for _ in range(7))
        raw_h = {(0, 1): (0, 1)}
        raw_k = {(1, 2): (1, 1)}
        h, k = ctx.gauge(raw_h), ctx.gauge(raw_k)
        original = GaugeChain.from_matrices(ctx, values)
        hk = original.gauge(h).gauge(k)
        kh = original.gauge(k).gauge(h)
        expected_hk = eager_gauge(eager_gauge(values, raw_h, m, modulus), raw_k, m, modulus)
        expected_kh = eager_gauge(eager_gauge(values, raw_k, m, modulus), raw_h, m, modulus)
        self.assertNotEqual(expected_hk, expected_kh)
        self.check_version(hk, expected_hk)
        self.check_version(kh, expected_kh)
        self.check_version(original.gauge(h.compose(k)), expected_hk)
        self.check_version(original, values)

    def test_unchanged_product_does_not_mean_unchanged_leaves(self):
        m, r, modulus, n = 3, 2, 1009, 9
        self.current_m, self.current_modulus = m, modulus
        ctx = Context(m=m, r=r, modulus=modulus)
        a = ((2, 0, 0), (0, 1, 0), (0, 0, 0))
        values = (a,) * n
        raw = {(0, 1): (0, n, -1)}  # t(n-t), zero at both boundaries
        original = GaugeChain.from_matrices(ctx, values)
        changed = original.gauge(ctx.gauge(raw))
        expected = eager_gauge(values, raw, m, modulus)
        self.assertNotEqual(expected, values)
        self.assertEqual(changed.product, original.product)
        self.check_version(changed, expected)
        self.check_version(original, values)

    def test_application_time_coordinates_survive_surgery(self):
        m, r, modulus = 3, 2, 1009
        self.current_m, self.current_modulus = m, modulus
        ctx = Context(m=m, r=r, modulus=modulus)
        rng = random.Random(8128)
        values = tuple(random_matrix(rng, m, modulus, singular=i % 3 == 0) for i in range(13))
        raw = {(0, 1): (3, -2, 1), (1, 2): (1, 1), (0, 2): (2, 0, -1, 0, 1)}
        seq = GaugeChain.from_matrices(ctx, values).gauge(ctx.gauge(raw))
        expected = eager_gauge(values, raw, m, modulus)
        left, right = seq.split(5)
        joined = right.concat(left)
        expected = expected[5:] + expected[:5]
        new = random_matrix(rng, m, modulus, singular=True)
        joined = joined.insert(4, new).delete(8)
        expected = expected[:4] + (new,) + expected[4:]
        expected = expected[:8] + expected[9:]
        raw2 = {(0, 1): (0, 1), (1, 2): (2, -1, 1)}
        joined = joined.range_gauge(2, 11, ctx.gauge(raw2))
        expected = expected[:2] + eager_gauge(expected[2:11], raw2, m, modulus) + expected[11:]
        self.check_version(joined, expected)
        self.check_version(seq, eager_gauge(values, raw, m, modulus))
        self.check_version(left, eager_gauge(values, raw, m, modulus)[:5])
        self.check_version(right, eager_gauge(values, raw, m, modulus)[5:])

    def test_randomized_full_persistence(self):
        for m, r, modulus, seed, steps in [
            (3, 1, 1009, 1022026, 900),
            (4, 2, 6, 2022026, 250),
            (2, 0, None, 3022026, 150),
        ]:
            self.current_m, self.current_modulus = m, modulus
            rng = random.Random(seed)
            ctx = Context(m=m, r=r, modulus=modulus)
            versions = [(GaugeChain.empty(ctx), ())]
            initial = tuple(random_matrix(rng, m, modulus, singular=i % 4 == 0)
                            for i in range(23))
            versions.append((GaugeChain.from_matrices(ctx, initial), initial))
            for step in range(steps):
                seq, values = rng.choice(versions)
                n = len(values)
                op = rng.randrange(8)
                produced = []
                if op in (0, 1):
                    raw = random_gauge(rng, m, r)
                    h = ctx.gauge(raw)
                    if op == 0:
                        produced.append((seq.gauge(h), eager_gauge(values, raw, m, modulus)))
                    else:
                        l = rng.randrange(n+1)
                        u = rng.randrange(l, n+1)
                        result = values[:l] + eager_gauge(values[l:u], raw, m, modulus) + values[u:]
                        produced.append((seq.range_gauge(l, u, h), result))
                elif op == 2:
                    k = rng.randrange(n+1)
                    left, right = seq.split(k)
                    produced.extend(((left, values[:k]), (right, values[k:])))
                    # Structural recombination must preserve every value and the original.
                    self.check_version(left.concat(right), values, rng)
                elif op == 3:
                    other, other_values = (seq, values) if step % 4 == 0 else rng.choice(versions)
                    if n + len(other_values) <= 160:
                        produced.append((seq.concat(other), values + other_values))
                    else:
                        left, _ = seq.split(n//2)
                        produced.append((left, values[:n//2]))
                elif op == 4 and n:
                    i = rng.randrange(n)
                    a = random_matrix(rng, m, modulus, singular=bool(step % 2))
                    produced.append((seq.replace(i, a), values[:i] + (a,) + values[i+1:]))
                elif op == 5 and n < 160:
                    i = rng.randrange(n+1)
                    a = random_matrix(rng, m, modulus, singular=bool(step % 2))
                    produced.append((seq.insert(i, a), values[:i] + (a,) + values[i:]))
                elif op == 6 and n:
                    i = rng.randrange(n)
                    produced.append((seq.delete(i), values[:i] + values[i+1:]))
                else:
                    self.check_version(seq, values, rng)
                for new_seq, new_values in produced:
                    self.check_version(new_seq, new_values, rng)
                    versions.append((new_seq, new_values))
                    METRICS["randomized_mutations"] += 1
                for old_seq, old_values in rng.sample(versions, min(3, len(versions))):
                    self.check_version(old_seq, old_values, rng)
            for old_seq, old_values in versions:
                self.check_version(old_seq, old_values)

    def test_long_history_has_bounded_tags(self):
        m, r, modulus = 3, 2, 1009
        self.current_m, self.current_modulus = m, modulus
        ctx = Context(m=m, r=r, modulus=modulus)
        rng = random.Random(4444)
        values = tuple(random_matrix(rng, m, modulus, singular=True) for _ in range(11))
        seq = GaugeChain.from_matrices(ctx, values)
        for _ in range(600):
            raw = random_gauge(rng, m, r)
            seq = seq.gauge(ctx.gauge(raw))
            values = eager_gauge(values, raw, m, modulus)
            stats = seq.storage_stats()
            self.assertLessEqual(stats["max_tag_coefficients"], ctx.tag_capacity)
            self.assertLessEqual(stats["max_tag_degree"], r * (m-1))
            METRICS["long_history_actions"] += 1
        self.check_version(seq, values)

    def test_large_self_concatenation_without_materialization(self):
        m, r, modulus = 3, 1, 1009
        self.current_m, self.current_modulus = m, modulus
        ctx = Context(m=m, r=r, modulus=modulus)
        a = ((2, 1, 0), (0, 3, 1), (0, 0, 0))
        seq = GaugeChain.from_matrices(ctx, (a,))
        for _ in range(20):
            seq = seq.concat(seq)
        n = 1 << 20
        self.assertEqual(len(seq), n)
        self.assertEqual(seq.product, mpow(a, n, modulus))
        stats = seq.storage_stats()
        self.assertLessEqual(stats["unique_nodes"], 200)
        raw = {(0, 1): (2, 3), (1, 2): (1, 1), (0, 2): (4, 0, 1)}
        changed = seq.gauge(ctx.gauge(raw))
        for i in (0, 1, 511, 12345, n-1):
            expected = mm(mm(unit_inverse(eval_gauge(raw, i, m, modulus), modulus),
                             a, modulus), eval_gauge(raw, i+1, m, modulus), modulus)
            self.assertEqual(changed.get(i), expected)
            METRICS["independent_range_checks"] += 1
        for l, u in ((0, n), (100, 200), (12345, 900000), (n, n)):
            expected = mm(mm(unit_inverse(eval_gauge(raw, l, m, modulus), modulus),
                             mpow(a, u-l, modulus), modulus),
                          eval_gauge(raw, u, m, modulus), modulus)
            self.assertEqual(changed.range_product(l, u), expected)
            METRICS["independent_range_checks"] += 1
        left, right = changed.split(17001)
        self.assertEqual(left.product, changed.range_product(0, 17001))
        self.assertEqual(right.product, changed.range_product(17001, n))
        self.assertEqual(left.concat(right).product, changed.product)
        self.assertEqual(seq.product, mpow(a, n, modulus))
        changed.validate()


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(IndependentValidation)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    summary = dict(METRICS)
    summary.update(tests_run=result.testsRun, failures=len(result.failures),
                   errors=len(result.errors), successful=result.wasSuccessful())
    print("INDEPENDENT_VALIDATION=" + json.dumps(summary, sort_keys=True))
    raise SystemExit(0 if result.wasSuccessful() else 1)

