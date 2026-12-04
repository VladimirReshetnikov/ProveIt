"""Independent branching, deletion, pointer, and AVL-allocation checks.

Run: python test_persistent_memory.py
Writes ../results/persistent_memory.json. The linked-list client
contains cycles (next/prev) and repeated incoming references, demonstrating that
the transformation does not require bounded in-degree or a tree-shaped heap.
No top-tree implementation is claimed by these tests.
"""

from __future__ import annotations

import json
import random
import unittest
from dataclasses import dataclass, replace
from pathlib import Path

from persistent_memory import MemoryArena, MemoryVersion, Statistics, Transaction, check_invariants


RESULTS: dict[str, object] = {}


def verify_cost_trace(stats: Statistics) -> None:
    for step in stats.trace:
        if step.operation == "read":
            assert step.node_allocations == 0
            assert step.node_visits <= step.height_before
        else:
            # Every visited level constructs at most three nodes, including
            # double rotations. This is checked against actual allocations.
            assert step.node_allocations <= 3 * (step.height_before + 1), step
            assert step.node_visits <= step.height_before, step


@dataclass(frozen=True, slots=True)
class Cell:
    value: int
    previous: int | None
    following: int | None


@dataclass(frozen=True, slots=True)
class FanInRecord:
    value: int
    target: int | None = None


def append(tx: Transaction[Cell], value: int) -> int:
    tail = tx.get_register("tail")
    address = tx.allocate(Cell(value, tail, None))
    if tail is None:
        tx.set_register("head", address)
    else:
        tx.write(tail, replace(tx.read(tail), following=address))
    tx.set_register("tail", address)
    tx.set_register("length", tx.get_register("length") + 1)
    tx.partition += value
    return address


def prepend(tx: Transaction[Cell], value: int) -> int:
    head = tx.get_register("head")
    address = tx.allocate(Cell(value, None, head))
    if head is None:
        tx.set_register("tail", address)
    else:
        tx.write(head, replace(tx.read(head), previous=address))
    tx.set_register("head", address)
    tx.set_register("length", tx.get_register("length") + 1)
    tx.partition += value
    return address


def remove(tx: Transaction[Cell], address: int) -> None:
    cell = tx.read(address)
    if cell.previous is None:
        tx.set_register("head", cell.following)
    else:
        tx.write(cell.previous, replace(tx.read(cell.previous), following=cell.following))
    if cell.following is None:
        tx.set_register("tail", cell.previous)
    else:
        tx.write(cell.following, replace(tx.read(cell.following), previous=cell.previous))
    assert tx.delete(address) == cell
    tx.set_register("length", tx.get_register("length") - 1)
    tx.partition -= cell.value


def check_list(version: MemoryVersion[Cell], expected: list[tuple[int, int]]) -> None:
    check_invariants(version)
    assert version.live_count == len(expected)
    assert version.register("length") == len(expected)
    assert version.partition == sum(value for _, value in expected)
    assert version.register("head") == (expected[0][0] if expected else None)
    assert version.register("tail") == (expected[-1][0] if expected else None)
    assert set(address for address, _ in version.items()) == set(address for address, _ in expected)
    forward: list[tuple[int, int]] = []
    address = version.register("head")
    previous = None
    while address is not None:
        assert len(forward) <= len(expected), "unexpected pointer cycle"
        cell = version.read(address)
        assert cell.previous == previous
        forward.append((address, cell.value))
        previous, address = address, cell.following
    assert forward == expected
    backward: list[tuple[int, int]] = []
    address = version.register("tail")
    following = None
    while address is not None:
        assert len(backward) <= len(expected), "unexpected pointer cycle"
        cell = version.read(address)
        assert cell.following == following
        backward.append((address, cell.value))
        following, address = address, cell.previous
    assert backward == list(reversed(expected))


class PersistentMemoryTests(unittest.TestCase):
    def test_avl_sequential_insert_random_delete_and_restore(self) -> None:
        rng = random.Random(0xA71)
        arena: MemoryArena[tuple[int, ...]] = MemoryArena()
        version = arena.empty(partition=0)
        tx = arena.begin(version, trace=True)
        addresses: list[int] = []
        checkpoints: list[tuple[MemoryVersion[tuple[int, ...]], dict[int, tuple[int, ...]]]] = []
        expected: dict[int, tuple[int, ...]] = {}
        for i in range(4096):
            address = tx.allocate((i, i * i))
            addresses.append(address)
            expected[address] = (i, i * i)
        full = tx.finish()
        self.assertEqual(dict(full.items()), expected)
        check_invariants(full)
        verify_cost_trace(tx.stats)
        insertion_stats = tx.stats.report()
        checkpoints.append((full, expected.copy()))
        order = addresses[:]
        rng.shuffle(order)
        version = full
        delete_nodes = 0
        maximum_delete_height = 0
        maximum_delete_nodes = 0
        for i, address in enumerate(order):
            tx = arena.begin(version, trace=True)
            self.assertEqual(tx.delete(address), expected.pop(address))
            version = tx.finish()
            verify_cost_trace(tx.stats)
            check_invariants(version)
            self.assertEqual(version.live_count, len(expected))
            delete_nodes += tx.stats.node_allocations
            maximum_delete_height = max(maximum_delete_height, tx.stats.maximum_height)
            maximum_delete_nodes = max(maximum_delete_nodes, tx.stats.maximum_nodes_per_map_operation)
            if i % 257 == 0:
                self.assertEqual(dict(version.items()), expected)
                checkpoints.append((version, expected.copy()))
        self.assertEqual(version.live_count, 0)
        self.assertEqual(version.height, 0)
        self.assertEqual(arena.allocated_addresses, 4096)
        for old, model in checkpoints:
            check_invariants(old)
            self.assertEqual(dict(old.items()), model)
        tx = arena.begin(version, trace=True)
        fresh = [tx.allocate((i,)) for i in range(32)]
        small = tx.finish()
        self.assertEqual(small.live_count, 32)
        self.assertGreater(min(fresh), max(addresses))
        self.assertEqual(full.live_count, 4096)
        verify_cost_trace(tx.stats)
        RESULTS["avl_insert_delete"] = {
            "insertions": 4096,
            "deletions": 4096,
            "retained_checkpoints_verified": len(checkpoints),
            "insertion_statistics": insertion_stats,
            "deletion_node_allocations": delete_nodes,
            "maximum_deletion_height": maximum_delete_height,
            "maximum_deletion_nodes_per_operation": maximum_delete_nodes,
            "final_live_after_clear": version.live_count,
            "final_live_after_reuse": small.live_count,
            "globally_issued_addresses": arena.allocated_addresses,
        }

    def test_random_branching_doubly_linked_lists(self) -> None:
        rng = random.Random(0xC0FFEE)
        arena: MemoryArena[Cell] = MemoryArena()
        versions = [arena.empty(head=None, tail=None, length=0, partition=0)]
        models: list[list[tuple[int, int]]] = [[]]
        nodes = reads = writes = deletes = map_operations = 0
        maximum_live = maximum_height = 0
        for step in range(3500):
            # Alternate arbitrary historical branches with extended lineages.
            parent = len(versions) - 1 if step % 3 else rng.randrange(len(versions))
            source, model = versions[parent], models[parent].copy()
            original_root = source._root
            tx = arena.begin(source, trace=True)
            action = rng.randrange(4) if model else rng.randrange(2)
            if action == 0:
                value = rng.randrange(-1000, 1001)
                address = append(tx, value)
                model.append((address, value))
            elif action == 1:
                value = rng.randrange(-1000, 1001)
                address = prepend(tx, value)
                model.insert(0, (address, value))
            elif action == 2:
                index = rng.randrange(len(model))
                address, _ = model.pop(index)
                remove(tx, address)
            else:
                index = rng.randrange(len(model))
                address, old_value = model[index]
                value = rng.randrange(-1000, 1001)
                tx.write(address, replace(tx.read(address), value=value))
                tx.partition += value - old_value
                model[index] = (address, value)
            child = tx.finish()
            versions.append(child)
            models.append(model)
            verify_cost_trace(tx.stats)
            check_list(child, model)
            self.assertIs(source._root, original_root)
            check_list(source, models[parent])
            other = rng.randrange(len(versions))
            check_list(versions[other], models[other])
            nodes += tx.stats.node_allocations
            reads += tx.stats.record_reads
            writes += tx.stats.record_writes
            deletes += tx.stats.record_deletions
            map_operations += tx.stats.map_operations
            maximum_live = max(maximum_live, tx.stats.maximum_live)
            maximum_height = max(maximum_height, tx.stats.maximum_height)
        for version, model in zip(versions, models):
            check_list(version, model)
        RESULTS["branching_doubly_linked_lists"] = {
            "operations": 3500,
            "retained_versions_verified": len(versions),
            "node_allocations": nodes,
            "record_reads": reads,
            "record_writes": writes,
            "record_deletions": deletes,
            "map_operations": map_operations,
            "maximum_live_records": maximum_live,
            "maximum_map_height": maximum_height,
            "globally_issued_addresses": arena.allocated_addresses,
        }

    def test_many_deleted_siblings_do_not_enlarge_live_dictionary(self) -> None:
        arena: MemoryArena[Cell] = MemoryArena()
        empty = arena.empty(head=None, tail=None, length=0, partition=0)
        tx = arena.begin(empty)
        model = [(append(tx, i), i) for i in range(128)]
        parent = tx.finish()
        siblings: list[MemoryVersion[Cell]] = []
        max_height = 0
        total_nodes = 0
        for branch in range(512):
            tx = arena.begin(parent, trace=True)
            local = model[:]
            for address, _ in model[:64]:
                remove(tx, address)
                local.pop(0)
            for i in range(64):
                value = 10000 * branch + i
                local.append((append(tx, value), value))
            child = tx.finish()
            siblings.append(child)
            verify_cost_trace(tx.stats)
            check_list(child, local)
            self.assertEqual(child.live_count, 128)
            self.assertEqual(parent.live_count, 128)
            max_height = max(max_height, child.height)
            total_nodes += tx.stats.node_allocations
        check_list(parent, model)
        self.assertEqual(arena.allocated_addresses, 128 + 512 * 64)
        self.assertLessEqual(max_height, 10)
        RESULTS["live_space_independent_of_history"] = {
            "siblings": len(siblings),
            "live_records_per_sibling": 128,
            "globally_issued_addresses": arena.allocated_addresses,
            "maximum_sibling_map_height": max_height,
            "total_new_dictionary_nodes": total_nodes,
        }

    def test_temporary_query_fork_discard_and_lifecycle(self) -> None:
        arena: MemoryArena[Cell] = MemoryArena()
        empty = arena.empty(head=None, tail=None, length=0, partition=0)
        tx = arena.begin(empty)
        model = [(append(tx, i), i) for i in range(8)]
        parent = tx.finish()
        root = parent._root
        before_items = list(parent.items())
        before_regs = parent.registers
        temporary = arena.begin(parent, trace=True)
        first, old_value = model[0]
        temporary.write(first, replace(temporary.read(first), value=999))
        temporary.partition += 999 - old_value
        remove(temporary, model[3][0])
        fresh = append(temporary, 77)
        result = temporary.partition
        self.assertEqual(result, sum(range(8)) + 999 - 3 + 77)
        verify_cost_trace(temporary.stats)
        temporary.discard()
        self.assertIs(parent._root, root)
        self.assertEqual(parent.registers, before_regs)
        self.assertEqual(list(parent.items()), before_items)
        check_list(parent, model)
        with self.assertRaises(KeyError):
            parent.read(fresh)
        with self.assertRaises(RuntimeError):
            temporary.read(first)
        with self.assertRaises(RuntimeError):
            tx.allocate(Cell(0, None, None))
        alien: MemoryArena[Cell] = MemoryArena()
        with self.assertRaises(ValueError):
            alien.begin(parent)
        # Pure retained-version reads preserve root, records, and all counters.
        pure_counter_snapshot = tx.stats.report()
        for _ in range(100):
            for address, value in model:
                self.assertEqual(parent.read(address).value, value)
        self.assertEqual(tx.stats.report(), pure_counter_snapshot)
        self.assertIs(parent._root, root)
        RESULTS["temporary_query"] = {
            "returned_scalar": result,
            "parent_partition_unchanged": parent.partition,
            "parent_live_count_unchanged": parent.live_count,
            "pure_reads_checked": 800,
            "temporary_statistics": temporary.stats.report(),
        }

    def test_failed_writes_and_payload_sharing(self) -> None:
        arena: MemoryArena[tuple[tuple[int, ...], ...]] = MemoryArena()
        payload = tuple(tuple(i * 16 + j for j in range(16)) for i in range(16))
        tx = arena.begin(arena.empty(), trace=True)
        addresses = [tx.allocate(payload) for _ in range(127)]
        parent = tx.finish()
        child_tx = arena.begin(parent, trace=True)
        original_root = child_tx._root
        with self.assertRaises(KeyError):
            child_tx.write(10**9, payload)
        with self.assertRaises(KeyError):
            child_tx.delete(10**9)
        self.assertIs(child_tx._root, original_root)
        replacement = ((-1,),)
        child_tx.write(addresses[-1], replacement)
        child = child_tx.finish()
        verify_cost_trace(child_tx.stats)
        for address in addresses:
            self.assertIs(parent.read(address), payload)
            self.assertIs(child.read(address), replacement if address == addresses[-1] else payload)
        # Exact identity confirms dictionary rebuilding does not copy matrix data.
        RESULTS["immutable_payload_sharing"] = {
            "matrix_entries": 256,
            "bindings": 127,
            "shared_payload_identity_checks": 254,
            "successful_overwrites": child_tx.stats.record_writes,
            "dictionary_node_allocations": child_tx.stats.node_allocations,
        }

    def test_unbounded_incoming_degree_needs_no_pointer_rewriting(self) -> None:
        arena: MemoryArena[FanInRecord] = MemoryArena()
        tx = arena.begin(arena.empty())
        hub = tx.allocate(FanInRecord(17))
        leaf_addresses = [tx.allocate(FanInRecord(i, hub)) for i in range(4096)]
        parent = tx.finish()
        before_leaves = [parent.read(address) for address in leaf_addresses]
        child_tx = arena.begin(parent, trace=True)
        child_tx.write(hub, FanInRecord(91))
        child = child_tx.finish()
        verify_cost_trace(child_tx.stats)
        check_invariants(parent)
        check_invariants(child)
        self.assertEqual(child.live_count, 4097)
        self.assertEqual(child_tx.stats.record_writes, 1)
        self.assertEqual(child_tx.stats.record_allocations, 0)
        self.assertEqual(child_tx.stats.record_deletions, 0)
        self.assertLessEqual(child_tx.stats.node_allocations, parent.height)
        for address, old_record in zip(leaf_addresses, before_leaves):
            # The very same incoming record resolves its numeric target through
            # two different memory roots. No incoming record is rewritten.
            self.assertIs(parent.read(address), old_record)
            self.assertIs(child.read(address), old_record)
            self.assertEqual(parent.read(old_record.target).value, 17)
            self.assertEqual(child.read(old_record.target).value, 91)
        RESULTS["unbounded_incoming_degree"] = {
            "incoming_records": len(leaf_addresses),
            "live_records": parent.live_count,
            "map_height": parent.height,
            "record_writes": child_tx.stats.record_writes,
            "rewritten_incoming_records": 0,
            "dictionary_node_allocations": child_tx.stats.node_allocations,
            "branch_specific_target_resolutions_checked": 2 * len(leaf_addresses),
        }


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(PersistentMemoryTests)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    RESULTS["test_summary"] = {
        "tests_run": result.testsRun,
        "failures": len(result.failures),
        "errors": len(result.errors),
        "passed": result.wasSuccessful(),
        "scope": "Persistent live-memory compiler, not a full top-tree implementation",
    }
    target = Path(__file__).resolve().parent.parent / "results" / "persistent_memory.json"
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(json.dumps(RESULTS, indent=2, sort_keys=True) + "\n")
    raise SystemExit(0 if result.wasSuccessful() else 1)
