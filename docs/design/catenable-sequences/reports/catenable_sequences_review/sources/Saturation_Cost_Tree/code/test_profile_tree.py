"""Reproducible independent checks for the persistent profile backend.

Run ``python3 code/test_profile_tree.py`` from the package root (or use the
absolute filename).  The standalone entry point writes a JSON result record
to ``results/profile_validation.json``.  The flat oracle deliberately uses
ordinary arrays and scans, independently of the AVL implementation.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q
import json
from pathlib import Path
import random
import unittest

from profile_tree import Profile, get_counters, reset_counters


SEED = 7218
TRIALS = 1000
PROBE_PIECES = 100_000
RESULTS: dict[str, object] = {}


@dataclass(frozen=True)
class Flat:
    left: tuple[Q, Q]
    pieces: tuple[tuple[Q, Q, Q], ...]

    def line_at(self, x: Q) -> tuple[Q, Q]:
        line = self.left
        for key, m, b in self.pieces:
            if key > x:
                break
            line = (m, b)
        return line

    def eval(self, x: Q) -> Q:
        m, b = self.line_at(x)
        return m * x + b

    def transform(self, a: Q, beta: Q, g: Q, d: Q) -> Flat:
        m, b = self.left
        return Flat((a * m + g, beta * m + b + d),
                    tuple(((x - beta) / a, a * m + g, beta * m + b + d)
                          for x, m, b in self.pieces))

    def splice(self, lo: Q, hi: Q, mid: Flat, la: Q, ra: Q) -> Flat:
        keys = sorted({lo, hi}
                      | {x for x, _, _ in self.pieces if x < lo or x > hi}
                      | {x for x, _, _ in mid.pieces if lo < x < hi})
        left = (self.left[0], self.left[1] + la)
        previous = left
        result: list[tuple[Q, Q, Q]] = []
        for x in keys:
            if x < lo:
                m, b = self.line_at(x)
                line = (m, b + la)
            elif x < hi:
                line = mid.line_at(x)
            else:
                m, b = self.line_at(x)
                line = (m, b + ra)
            if line != previous:
                result.append((x, *line))
                previous = line
        return Flat(left, tuple(result))


def make_pair(rng: random.Random) -> tuple[Profile, Flat]:
    m, b = Q(rng.randint(-5, 5)), Q(rng.randint(-5, 5))
    left = (m, b)
    records: list[tuple[Q, Q, Q]] = []
    for xx in sorted(rng.sample(range(-30, 31), rng.randint(0, 25))):
        x = Q(xx)
        nm = Q(rng.randint(-5, 5))
        nb = m * x + b - nm * x
        if (nm, nb) != (m, b):
            records.append((x, nm, nb))
        m, b = nm, nb
    return Profile.from_pieces(*left, records), Flat(left, tuple(records))


class ProfileTests(unittest.TestCase):
    def test_randomized_branching_profiles(self) -> None:
        rng = random.Random(SEED)
        versions = [make_pair(rng) for _ in range(30)]
        transforms = splices = comparisons = 0
        for _trial in range(TRIALS):
            profile, oracle = rng.choice(versions)
            if rng.randrange(3) == 0:
                alpha = Q(rng.randint(1, 4), rng.randint(1, 4))
                beta = Q(rng.randint(-5, 5))
                gamma = Q(rng.randint(-3, 3))
                delta = Q(rng.randint(-3, 3))
                reset_counters()
                candidate = profile.transform(alpha, beta, gamma, delta)
                self.assertLessEqual(get_counters()["new_nodes"], 1)
                expected = oracle.transform(alpha, beta, gamma, delta)
                transforms += 1
            else:
                middle, mid_oracle = rng.choice(versions)
                lo = Q(rng.randint(-40, 30))
                hi = lo + Q(rng.randint(1, 30))
                la, ra = Q(rng.randint(-5, 5)), Q(rng.randint(-5, 5))
                # Force continuity using an affine correction to the middle.
                dlow = oracle.eval(lo) + la - mid_oracle.eval(lo)
                dhigh = oracle.eval(hi) + ra - mid_oracle.eval(hi)
                gamma = (dhigh - dlow) / (hi - lo)
                delta = dlow - gamma * lo
                middle = middle.transform(1, 0, gamma, delta)
                mid_oracle = mid_oracle.transform(Q(1), Q(0), gamma, delta)
                candidate = profile.splice(lo, hi, middle,
                                           left_add=la, right_add=ra)
                expected = oracle.splice(lo, hi, mid_oracle, la, ra)
                splices += 1
            candidate.assert_valid()
            self.assertEqual(candidate.breakpoints(), list(expected.pieces))
            xs = [Q(rng.randint(-60, 60), rng.randint(1, 4)) for _ in range(12)]
            xs += [x for x, _, _ in expected.pieces]
            for x in xs:
                self.assertEqual(candidate.eval(x), expected.eval(x))
                self.assertEqual(candidate.line_at(x), expected.line_at(x))
                comparisons += 2
            # Old versions are checked after the update, exercising persistence.
            profile.assert_valid()
            self.assertEqual(profile.breakpoints(), list(oracle.pieces))
            versions.append((candidate, expected))
        RESULTS["randomized"] = {
            "seed": SEED,
            "trials": TRIALS,
            "transformations": transforms,
            "splices": splices,
            "retained_versions": len(versions),
            "exact_value_and_line_comparisons": comparisons,
            "flat_oracle_breakpoints_compared": True,
            "avl_continuity_and_canonical_invariants_checked": True,
        }

    def test_large_discard_uses_only_boundary_paths(self) -> None:
        records: list[tuple[int, Q, Q]] = []
        m = b = Q(0)
        for x in range(PROBE_PIECES):
            nm = Q(x % 3)
            nb = m * x + b - nm * x
            records.append((x, nm, nb))
            m, b = nm, nb
        profile = Profile.from_pieces(0, 0, records)
        lo, hi = Q(1), Q(PROBE_PIECES - 1)
        slope = (profile.eval(hi) - profile.eval(lo)) / (hi - lo)
        intercept = profile.eval(lo) - slope * lo
        reset_counters()
        result = profile.splice(lo, hi, Profile.linear(slope, intercept))
        operation_counts = get_counters()
        self.assertLess(operation_counts["node_visits"], 300)
        self.assertLess(operation_counts["new_nodes"], 300)
        result.assert_valid()
        profile.assert_valid()
        self.assertEqual(result.eval(lo), profile.eval(lo))
        self.assertEqual(result.eval(hi), profile.eval(hi))
        RESULTS["large_discard"] = {
            "supplied_piece_records": PROBE_PIECES,
            "input_knots_after_canonicalization": profile.node_count,
            "retained_knots": result.node_count,
            "operation_counters_excluding_diagnostics": operation_counts,
            "original_profile_still_valid": True,
        }

    def test_contract_boundaries(self) -> None:
        p = Profile.from_pieces(0, 0, [(0, 1, 0), (2, 0, 2)])
        self.assertEqual(p.line_before(0), (Q(0), Q(0)))
        self.assertEqual(p.line_at(0), (Q(1), Q(0)))
        self.assertEqual(p.line_at(2), (Q(0), Q(2)))
        self.assertIs(p.transform(1, 0, 0, 0), p)
        with self.assertRaises(ValueError):
            p.transform(0, 0)
        with self.assertRaises(ValueError):
            p.transform(-1, 0)
        with self.assertRaises(ValueError):
            p.splice(1, 1, Profile.linear())
        with self.assertRaises(ValueError):
            p.splice(0, 2, Profile.linear(0, 7))
        with self.assertRaises(ValueError):
            Profile.from_pieces(0, 0, [(1, 0, 5)])
        q = Profile.from_pieces(0, 0, [(0, 2, 0), (0, 1, 0), (2, 1, 0)])
        self.assertEqual(q.breakpoints(), [(Q(0), Q(1), Q(0))])
        RESULTS["contracts"] = {"passed": True}


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(ProfileTests)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    RESULTS["success"] = result.wasSuccessful()
    RESULTS["tests_run"] = result.testsRun
    RESULTS["failures"] = len(result.failures)
    RESULTS["errors"] = len(result.errors)
    output = Path(__file__).resolve().parents[1] / "results" / "profile_validation.json"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(RESULTS, indent=2, sort_keys=True) + "\n")
    print(f"Validation record: {output}")
    raise SystemExit(0 if result.wasSuccessful() else 1)
