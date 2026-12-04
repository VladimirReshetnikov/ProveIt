"""Independent and adversarial checks. Run: python3 verify.py"""

from __future__ import annotations

import itertools
import json
from pathlib import Path
import platform
import random
import time
import unittest

import parametric_windows as pw
from parametric_windows import (
    Family, Fingerprint, L, P, PRIME, Stats, Token, exact_mapping, verify_certificate,
)


COUNTS = {"branching_edits": 0, "window_pairs": 0,
          "direct_fingerprint_checks": 0, "negative_certificates": 0,
          "distinct_count_checks": 0, "lce_checks": 0,
          "small_substitution_cases": 0}


def direct_hash(data: tuple[Token, ...], a: int, b: int, origin: int,
                bases: tuple[int,int]) -> Fingerprint:
    """Scan the original window, keeping its origin even for a sliced hash."""
    previous: dict[int,int] = {}
    distances, kinds, literals = [0,0], [0,0], [0,0]
    for i in range(origin,b):
        token = data[i]
        distance = 0
        if token.kind == "P":
            if token.value in previous:
                distance = i-previous[token.value]
            previous[token.value] = i
        if i < a:
            continue
        for j,base in enumerate(bases):
            weight = pow(base,i-origin,PRIME)
            distances[j] = (distances[j] + distance*weight) % PRIME
            if token.kind == "L":
                kinds[j] = (kinds[j]+weight) % PRIME
                literals[j] = (literals[j]+token.value*weight) % PRIME
    return Fingerprint(b-a,tuple(distances),tuple(kinds),tuple(literals))


def exact_lce(a: tuple[Token,...], i: int, b: tuple[Token,...], j: int,
              limit: int) -> int:
    # This oracle checks a partial bijection directly, not predecessor encodings.
    forward, backward = {}, {}
    for offset in range(limit):
        x,y = a[i+offset],b[j+offset]
        if x.kind != y.kind:
            return offset
        if x.kind == "L":
            if x.value != y.value:
                return offset
        else:
            if (x.value in forward and forward[x.value] != y.value
                    or y.value in backward and backward[y.value] != x.value):
                return offset
            forward[x.value],backward[y.value] = y.value,x.value
    return limit


class Verification(unittest.TestCase):
    def assert_hash(self, version, data, left, right):
        self.assertEqual(version.fingerprint(left,right),
                         direct_hash(data,left,right,left,version.family.bases))
        COUNTS["direct_fingerprint_checks"] += 1
        self.assertEqual(version.distinct_parameters(left,right),
                         len({t.value for t in data[left:right] if t.kind == "P"}))
        COUNTS["distinct_count_checks"] += 1

    def check_pair(self, a, aa, left, b, bb, other_left, length):
        expected = exact_mapping(aa[left:left+length],bb[other_left:other_left+length]) is not None
        observed = a.parameterized_equal(left,b,other_left,length)
        self.assertEqual(observed,expected)
        COUNTS["window_pairs"] += 1
        if not observed:
            certificate = a.negative_certificate(left,b,other_left,length)
            self.assertIsNotNone(certificate)
            self.assertTrue(verify_certificate(a,left,b,other_left,length,certificate))
            COUNTS["negative_certificates"] += 1

    def test_empty_singleton_and_invalid_arguments(self):
        empty = Family(0,seed=17).build([])
        empty.validate()
        self.assertEqual(empty.fingerprint(0,0),Fingerprint(0,(0,0),(0,0),(0,0)))
        self.assertEqual(empty.distinct_parameters(0,0),0)
        self.assertEqual(empty.parameterized_lce(0,empty,0),0)
        with self.assertRaises(IndexError): empty.substitute(0,P(1))
        family = Family(1,seed=17)
        a,b,c = family.build([P(7)]),family.build([P(-2)]),family.build([L(0)])
        self.assertTrue(a.whole_equal(b))
        self.assertFalse(a.whole_equal(c))
        self.assertEqual(a.parameterized_lce(1,b,1),0)
        with self.assertRaises(IndexError): a.fingerprint(0,2)
        with self.assertRaises(IndexError): a.fingerprint(-1,0)
        with self.assertRaises(IndexError): a.parameterized_lce(0,b,0,2)
        with self.assertRaises(ValueError): L(PRIME)
        with self.assertRaises(ValueError): L(-1)
        with self.assertRaises(ValueError): a.whole_equal(Family(1,seed=18).build([P(7)]))

    def test_literal_codes_and_type_separation(self):
        family = Family(3,seed=31)
        choices = [(P(0),P(0),P(1)),(L(0),P(0),P(1)),
                   (L(PRIME-1),L(0),P(0)),(L(0),L(PRIME-1),P(0))]
        for data in choices:
            data = tuple(data)
            version = family.build(data)
            version.validate()
            for left in range(4):
                for right in range(left,4):
                    self.assert_hash(version,data,left,right)

    def test_forced_collision_is_not_a_positive_certificate(self):
        # Difference polynomial 6-5*x+x*x = (x-2)*(x-3). This intentional
        # collision checks the documented interface boundary, not random luck.
        family = Family(3,bases=(2,3))
        a = family.build([L(6),L(0),L(1)])
        b = family.build([L(0),L(5),L(0)])
        self.assertTrue(a.whole_equal(b))
        self.assertIsNone(a.negative_certificate(0,b,0,3))
        self.assertIsNone(a.exact_window_mapping(0,b,0,3))

    def test_boundary_clipping_and_original_origin(self):
        family = Family(6,seed=20261203)
        aa = (P(1),P(1),L(0),P(1),P(2),P(1))
        bb = (P(99),L(7),L(0),P(8),P(9),P(8))
        a,b = family.build(aa),family.build(bb)
        self.check_pair(a,aa,3,b,bb,3,3)
        self.assertTrue(a.parameterized_equal(3,b,3,3))
        self.assertEqual(a.window_tokens(3,6),aa[3:6])
        self.assertEqual(tuple(a.iter_window(3,6)),aa[3:6])
        self.assertEqual(a.exact_window_mapping(3,b,3,3),{1:8,2:9})
        for origin in range(7):
            for lo in range(origin,7):
                for hi in range(lo,7):
                    self.assertEqual(a.encoding_slice_fingerprint(lo,hi,origin),
                                     direct_hash(aa,lo,hi,origin,family.bases))
                    COUNTS["direct_fingerprint_checks"] += 1
        small = Family(3,seed=41)
        x,y = small.build([P(1),P(2),P(1)]),small.build([P(4),P(5),P(6)])
        cert = x.negative_certificate(0,y,0,3)
        self.assertEqual(cert.offsets,(0,2))
        self.assertTrue(verify_certificate(x,0,y,0,3,cert))

    def test_renaming_requires_bijection_and_preserves_literals(self):
        family = Family(8,seed=37)
        aa = (P(1),P(2),P(1),L(9),P(3),P(2),L(0),P(3))
        bb = tuple(P(100-7*t.value) if t.kind == "P" else t for t in aa)
        a,b = family.build(aa),family.build(bb)
        self.assertTrue(a.whole_equal(b))
        self.assertEqual(exact_mapping(aa,bb),{1:93,2:86,3:79})
        for left in range(9):
            for right in range(left,9):
                self.check_pair(a,aa,left,b,bb,left,right-left)
        merged = b.substitute(1,P(93))
        self.assertFalse(a.whole_equal(merged))
        self.assertIsNone(exact_mapping(aa,merged.tokens()))

    def test_three_changed_links_and_transient_duplicate_keys(self):
        family = Family(5,seed=43)
        data = (P(1),P(2),P(2),P(1),P(2))
        a = family.build(data)
        stats = Stats()
        b = a.substitute(2,P(1),stats)
        self.assertEqual(stats.logical_changes,3)
        b.validate(); a.validate()
        self.assertEqual(a.tokens(),data)
        self.assertEqual(b.tokens(),(P(1),P(2),P(1),P(1),P(2)))
        no_op = Stats()
        self.assertIs(b.substitute(2,P(1),no_op),b)
        self.assertEqual(no_op.nodes,0)
        self.assertEqual(no_op.logical_changes,0)

    def test_zero_modular_weight_does_not_delete_count(self):
        t = pw._schange(None,7,1,(1,2),None)
        t = pw._schange(t,7,1,(PRIME-1,PRIME-2),None)
        self.assertEqual(pw._ssuffix(t,0,None),((0,0),2))
        t = pw._schange(t,7,-1,(PRIME-1,PRIME-2),None)
        self.assertEqual(pw._ssuffix(t,0,None),((PRIME-1,PRIME-2),1))
        t = pw._schange(t,7,-1,(1,2),None)
        self.assertIsNone(t)

    def test_exhaustive_small_substitutions(self):
        alphabet = (P(0),P(1),L(0))
        for n in range(1,5):
            family = Family(n,seed=101+n)
            for aa in itertools.product(alphabet,repeat=n):
                a = family.build(aa)
                for i in range(n):
                    for token in alphabet:
                        stats = Stats()
                        b = a.substitute(i,token,stats)
                        bb = aa[:i]+(token,)+aa[i+1:]
                        self.assertEqual(b.tokens(),bb)
                        self.assertLessEqual(stats.logical_changes,3)
                        b.validate()
                        for left in range(n+1):
                            for right in range(left,n+1):
                                self.assert_hash(b,bb,left,right)
                        COUNTS["small_substitution_cases"] += 1
                self.assertEqual(a.tokens(),aa)

    def test_exhaustive_small_equal_length_windows(self):
        family = Family(3,seed=131)
        data = list(itertools.product((P(0),P(1),L(0)),repeat=3))
        versions = [family.build(a) for a in data]
        for a,aa in zip(versions,data):
            for b,bb in zip(versions,data):
                for length in range(4):
                    for left in range(4-length):
                        for right in range(4-length):
                            self.check_pair(a,aa,left,b,bb,right,length)

    def test_randomized_branching_history(self):
        rng = random.Random(20261203)
        n = 47
        family = Family(n,seed=20261203)
        def token():
            return P(rng.randrange(-4,9)) if rng.randrange(5) else L(rng.randrange(4))
        initial = tuple(token() for _ in range(n))
        models,versions = [initial],[family.build(initial)]
        for step in range(2500):
            parent = rng.randrange(len(versions))
            index,new = rng.randrange(n),token()
            stats = Stats()
            version = versions[parent].substitute(index,new,stats)
            model = models[parent][:index]+(new,)+models[parent][index+1:]
            self.assertLessEqual(stats.logical_changes,3)
            self.assertLessEqual(stats.nodes,100*(n.bit_length()+1)**2)
            versions.append(version); models.append(model)
            COUNTS["branching_edits"] += 1
            if step % 25 == 0:
                version.validate()
            self.assertEqual(versions[parent].tokens(),models[parent])
            for _ in range(4):
                left = rng.randrange(n+1)
                right = rng.randrange(left,n+1)
                self.assert_hash(version,model,left,right)
                q = rng.randrange(len(versions))
                length = rng.randrange(n+1)
                l1,l2 = rng.randrange(n-length+1),rng.randrange(n-length+1)
                self.check_pair(version,model,l1,versions[q],models[q],l2,length)
            q = rng.randrange(len(versions))
            l1,l2 = rng.randrange(n+1),rng.randrange(n+1)
            maximum = min(n-l1,n-l2)
            self.assertEqual(version.parameterized_lce(l1,versions[q],l2),
                             exact_lce(model,l1,models[q],l2,maximum))
            COUNTS["lce_checks"] += 1
        for index in rng.sample(range(len(versions)),50):
            versions[index].validate()
            self.assertEqual(versions[index].tokens(),models[index])

    def test_branch_replay_counts_and_constant_whole_queries(self):
        n = 1024
        family = Family(n,seed=997)
        data = tuple(P(i%7) for i in range(n))
        version = family.build(data)
        counts = []
        for _ in range(100):
            stats = Stats()
            child = version.substitute(511,P(3),stats)
            counts.append((stats.visits,stats.nodes,stats.logical_changes))
            whole = Stats()
            child.whole_equal(version,whole)
            self.assertEqual((whole.visits,whole.nodes,whole.cache_reads),(0,0,2))
        self.assertEqual(len(set(counts)),1)
        version.validate()


if __name__ == "__main__":
    start = time.perf_counter()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Verification)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    report = {"status": "passed" if result.wasSuccessful() else "failed",
              "tests_run": result.testsRun, "failures": len(result.failures),
              "errors": len(result.errors), "python": platform.python_version(),
              "seconds": round(time.perf_counter()-start,3),
              "test_seed": 20261203, "counts": COUNTS,
              "meaning": "Executable finite tests, not a proof or a collision-freedom guarantee."}
    Path("verification_results.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report,indent=2))
    raise SystemExit(0 if result.wasSuccessful() else 1)
