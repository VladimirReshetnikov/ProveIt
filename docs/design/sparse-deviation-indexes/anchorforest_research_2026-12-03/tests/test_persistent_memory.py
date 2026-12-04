"""Exact branch-local address, retirement, and live-size adapter tests."""

from __future__ import annotations

import random
import sys
import unittest
from dataclasses import FrozenInstanceError
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"src"))
from persistent_memory import MAX_RECORD_WORDS, Memory


class PersistentMemoryTests(unittest.TestCase):
    def test_branch_local_addresses_and_indirection(self):
        empty = Memory()
        ancestor, pointer = empty.allocate((100, None))
        left, la = ancestor.allocate((pointer, 1))
        right, ra = ancestor.allocate((pointer, 2))
        self.assertEqual(la, ra)
        self.assertEqual(left.read(la), (pointer, 1))
        self.assertEqual(right.read(ra), (pointer, 2))
        self.assertFalse(ancestor.contains(la))
        left = left.write(pointer, (300, None))
        right = right.retire(pointer)
        # Resolve the pointed-to address through the correct current map.
        self.assertEqual(left.read(left.read(la)[0]), (300, None))
        with self.assertRaises(KeyError): right.read(right.read(ra)[0])
        self.assertEqual(ancestor.read(pointer), (100, None))
        self.assertEqual(empty.alive_count, 0)
        self.assertIs(ancestor, ancestor.fork())

    def test_retirement_reduces_height(self):
        memory = Memory()
        addresses = []
        for i in range(2048):
            memory, address = memory.allocate((i,))
            addresses.append(address)
        full = memory
        for address in addresses[1:]:
            memory = memory.retire(address)
        self.assertEqual(memory.alive_count, 1)
        self.assertEqual(memory.height, 1)
        self.assertEqual(memory.next_address, 2048)
        self.assertEqual(memory.read_with_stats(addresses[0]).probes, 1)
        self.assertEqual(full.alive_count, 2048)
        self.assertGreater(full.height, 10)
        self.assertEqual(full.read(addresses[-1]), (2047,))
        self.assertEqual(memory.retire(addresses[0]).height, 0)

    def test_long_history_fixed_live_support(self):
        memory, anchor = Memory().allocate((999,))
        retained = memory
        maximum_height = 0
        maximum_allocation = 0
        for i in range(4096):
            memory, address = memory.allocate((anchor, i))
            maximum_height = max(maximum_height, memory.height)
            maximum_allocation = max(maximum_allocation, memory.last_stats.allocated_avl_nodes)
            memory = memory.retire(address)
            self.assertEqual(memory.alive_count, 1)
            self.assertEqual(memory.height, 1)
        self.assertEqual(memory.next_address, 4097)
        self.assertEqual(maximum_height, 2)
        self.assertEqual(maximum_allocation, 2)
        self.assertEqual(retained.read(anchor), (999,))
        self.assertEqual(retained.next_address, 1)

    def test_repeated_forks_from_same_ancestor(self):
        ancestor = Memory()
        for i in range(128):
            ancestor, _ = ancestor.allocate((i,))
        branches = []
        for i in range(250):
            branch = ancestor.write(i % 128, (-i,))
            branch, address = branch.allocate((i, 17))
            self.assertEqual(address, 128)
            self.assertLessEqual(branch.last_stats.allocated_avl_nodes, 3*(ancestor.height+2))
            branches.append(branch)
        self.assertEqual(ancestor.records(), tuple((i, (i,)) for i in range(128)))
        for i, branch in enumerate(branches):
            self.assertEqual(branch.read(128), (i, 17))
            self.assertEqual(branch.read(i % 128), (-i,))
            branch.assert_invariants()

    def test_random_branching_against_dict(self):
        rng = random.Random(308117)
        versions = [(Memory(), {})]
        for _ in range(1800):
            old, expected_old = rng.choice(versions)
            expected = dict(expected_old)
            if not expected or rng.random() < .48:
                record = tuple(rng.randrange(-100, 101) for _ in range(rng.randrange(9)))
                new, address = old.allocate(record)
                expected[address] = record
            else:
                address = rng.choice(list(expected))
                if rng.random() < .5:
                    new = old.retire(address)
                    del expected[address]
                else:
                    record = (rng.randrange(999), None)
                    new = old.write(address, record)
                    expected[address] = record
            new.assert_invariants()
            self.assertEqual(dict(new.records()), expected)
            self.assertEqual(dict(old.records()), expected_old)
            self.assertEqual(new.alive_count, len(expected))
            for address, record in expected.items():
                result = new.read_with_stats(address)
                self.assertEqual(result.record, record)
                self.assertLessEqual(result.probes, new.height)
            versions.append((new, expected))
            if len(versions) > 90:
                del versions[rng.randrange(1, len(versions))]

    def test_invalid_records_and_absent_addresses(self):
        memory = Memory()
        with self.assertRaises(TypeError): memory.allocate([1, 2])
        with self.assertRaises(TypeError): memory.allocate(((1, 2),))
        with self.assertRaises(ValueError): memory.allocate(tuple(range(MAX_RECORD_WORDS+1)))
        with self.assertRaises(ValueError): memory.read(-1)
        with self.assertRaises(KeyError): memory.read(0)
        with self.assertRaises(KeyError): memory.write(0, ())
        with self.assertRaises(KeyError): memory.retire(0)
        with self.assertRaises(FrozenInstanceError): memory.next_address = 8


if __name__ == "__main__":
    unittest.main()
