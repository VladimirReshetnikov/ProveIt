#!/usr/bin/env python3
"""Finite checks for serial_memory_space.tex; standard library only.

This checks the new replay reduction and its parameter accounting.  It does
not implement the imported algebraic evaluator or certify its correctness.
All decisive checks below use exact integers and raw controller encodings.
"""
from __future__ import annotations

import itertools
import json
import math
import random
from pathlib import Path


def ceil_div(a: int, b: int) -> int:
    return (a + b - 1) // b


def ceil_root(n: int, exponent: int) -> int:
    lo, hi = 0, 1
    while hi**exponent < n:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid**exponent >= n:
            hi = mid
        else:
            lo = mid
    return hi


class SerialSystem:
    """A small data-dependent-address system with malformed raw controllers."""

    def __init__(self, cells: int, cap: int = 2):
        self.cells = cells
        self.cap = cap
        self.time_bits = max(1, cap.bit_length())
        self.raw_count = 1 << (self.time_bits + 4)

    def encode(self, time: int, state: int, register: int) -> int:
        return (time << 4) | (state << 2) | register

    def decode(self, raw: int) -> tuple[int, int, int] | None:
        time, state, register = raw >> 4, (raw >> 2) & 3, raw & 3
        if time > self.cap or state == 3:
            return None
        return time, state, register

    def selector(self, raw: int) -> int:
        decoded = self.decode(raw)
        return 0 if decoded is None else (decoded[1] + decoded[2]) % self.cells

    def step(self, raw: int, word: int) -> tuple[int, int]:
        decoded = self.decode(raw)
        if decoded is None:
            # A unique, canonical dummy successor; outgoing comparisons remain raw.
            return self.encode(self.cap, 0, 0), word
        time, state, register = decoded
        if time == self.cap or state == 2:
            return raw, word
        next_state = (state + word + register) % 3
        next_register = (register + word + 1) % 4
        next_word = (word + state + 1) % 4
        return self.encode(time + 1, next_state, next_register), next_word

    def reference(self, first: int, memory: tuple[int, ...], length: int):
        memory = list(memory)
        controllers = [first]
        for _ in range(length):
            i = self.selector(controllers[-1])
            nxt, memory[i] = self.step(controllers[-1], memory[i])
            controllers.append(nxt)
        return tuple(controllers), tuple(memory)

    def replay(self, index: int, controllers: tuple[int, ...], word: int):
        flag = True
        for incoming, proposed_outgoing in zip(controllers, controllers[1:]):
            if self.selector(incoming) == index:
                computed_outgoing, word = self.step(incoming, word)
                flag = flag and computed_outgoing == proposed_outgoing
        return word, flag

    def all_flags(self, controllers, memory):
        result = [self.replay(i, controllers, memory[i]) for i in range(self.cells)]
        return all(flag for _, flag in result), tuple(word for word, _ in result)


def check_replay() -> dict:
    model = SerialSystem(2, cap=2)
    one_step_cases = 0
    malformed_first_cases = 0
    for first in range(model.raw_count):
        for memory in itertools.product(range(4), repeat=2):
            true_list, true_memory = model.reference(first, memory, 1)
            passing = []
            for proposed in range(model.raw_count):
                ok, replayed = model.all_flags((first, proposed), memory)
                assert ok == (proposed == true_list[-1])
                if ok:
                    assert replayed == true_memory
                    passing.append(proposed)
                one_step_cases += 1
            assert passing == [true_list[-1]]
            malformed_first_cases += int(model.decode(first) is None)

    # Exhaustive two-controller guesses, including all malformed encodings.
    two_step_cases = 0
    for first in [model.encode(0, s, r) for s in range(2) for r in range(2)]:
        for memory in [(0, 0), (0, 3), (3, 0), (2, 1)]:
            true_list, true_memory = model.reference(first, memory, 2)
            passes = 0
            for suffix in itertools.product(range(model.raw_count), repeat=2):
                proposed = (first,) + suffix
                ok, replayed = model.all_flags(proposed, memory)
                assert ok == (proposed == true_list)
                if ok:
                    passes += 1
                    assert replayed == true_memory
                two_step_cases += 1
            assert passes == 1

    # A round predicate must replay the entire epoch prefix, not just its suffix.
    rng = random.Random(137)
    prefix_cases = 0
    for cells in [2, 3, 5]:
        model = SerialSystem(cells, cap=5)
        for _ in range(80):
            memory = tuple(rng.randrange(4) for _ in range(cells))
            first = model.encode(0, rng.randrange(2), rng.randrange(4))
            true_list, true_memory = model.reference(first, memory, 5)
            ok, replayed = model.all_flags(true_list, memory)
            assert ok and replayed == true_memory
            for j in range(1, 6):
                for _ in range(10):
                    bad = list(true_list)
                    replacement = rng.randrange(model.raw_count)
                    bad[j] = replacement
                    ok, _ = model.all_flags(tuple(bad), memory)
                    assert ok == (tuple(bad) == true_list)
                    prefix_cases += 1
    return {
        "exhaustive_raw_one_step_cases": one_step_cases,
        "malformed_initial_controller_memory_pairs": malformed_first_cases,
        "exhaustive_raw_two_step_cases": two_step_cases,
        "full_epoch_prefix_mutation_cases": prefix_cases,
    }


def check_weighted_paths() -> dict:
    cases = 0
    largest_weight = 0
    for epochs in range(1, 31):
        for rounds in range(1, 31):
            for controller_bits in [1, 2, 7, 31]:
                heavy = rounds * controller_bits + 1
                previous_cell = 0
                previous_final = 0
                for epoch in range(epochs):
                    cell = 0 if epoch == 0 else 1 + max(previous_cell, previous_final)
                    history = 0 if epoch == 0 else 1 + previous_final
                    for _ in range(rounds):
                        history = max(history + 1, cell + heavy)
                    previous_cell, previous_final = cell, history
                exact_formula = epochs * (rounds + rounds * controller_bits + 1) - 1
                assert previous_final == exact_formula
                assert previous_final <= epochs * (rounds + rounds * controller_bits + 2)
                largest_weight = max(largest_weight, previous_final)
                cases += 1
    return {"weighted_DAG_parameter_cases": cases, "largest_checked_path_weight": largest_weight}


def check_offsets() -> dict:
    rng = random.Random(20261202)
    cases = 0
    rectangle_cases = 0
    for dimensions in range(1, 5):
        for tapes in range(1, 4):
            for _ in range(15):
                positions = [[0] * dimensions for _ in range(tapes)]
                active = 0
                moves, switches = [], 0
                for _ in range(80):
                    axis = rng.randrange(dimensions)
                    direction = rng.choice([-1, 0, 1])
                    before = tuple(positions[active])
                    positions[active][axis] += direction
                    after = tuple(positions[active])
                    new_active = rng.randrange(tapes) if rng.randrange(4) == 0 else active
                    switches += new_active != active
                    moves.append((active, axis, before, after, new_active))
                    active = new_active
                actual_moves = sum(before != after for _, _, before, after, _ in moves)
                for side in range(1, 10):
                    crossings = []
                    for offset in range(side):
                        count = sum(
                            (before[axis] - offset) // side != (after[axis] - offset) // side
                            for _, axis, before, after, _ in moves
                        )
                        crossings.append(count)
                    assert sum(crossings) == actual_moves
                    assert min(crossings) * side <= len(moves)
                    assert min(crossings) + switches + 1 <= len(moves) // side + switches + 1
                    cases += 1
                if dimensions <= 2:
                    for sides in itertools.product(range(1, 5), repeat=dimensions):
                        counts = []
                        for offsets in itertools.product(*(range(b) for b in sides)):
                            count = sum(
                                (before[axis] - offsets[axis]) // sides[axis]
                                != (after[axis] - offsets[axis]) // sides[axis]
                                for _, axis, before, after, _ in moves
                            )
                            counts.append(count)
                        volume = math.prod(sides)
                        scaled_expected = sum(
                            (volume // sides[axis])
                            for _, axis, before, after, _ in moves if before != after
                        )
                        assert sum(counts) == scaled_expected
                        assert min(counts) * volume <= scaled_expected
                        rectangle_cases += 1
    return {"common_shift_averaging_cases": cases, "rectangular_averaging_cases": rectangle_cases}


def profile_budget(movements: tuple[int, ...], switches: int):
    a = [h + 1 for h in movements]
    K = 1
    subsets = [subset for k in range(1, len(a) + 1)
               for subset in itertools.combinations(range(len(a)), k)]
    def large_enough():
        return ((switches + 1)**2 <= K**3 and
                all(math.prod(a[i] for i in subset)**2 <= K**(3 * len(subset) + 2)
                    for subset in subsets))
    while not large_enough():
        K *= 4
    denominator = math.isqrt(K)**3
    sides = [max(1, ceil_div(v, denominator)) for v in a]
    initial_volume = math.prod(sides)
    if initial_volume < K:
        sides[0] *= ceil_div(K, initial_volume)
    return K, sides


def check_parameters() -> dict:
    serial_cases = 0
    for R in list(range(1, 1001)) + [10**k for k in range(4, 19)]:
        k = ceil_root(R + 1, 3)
        L = k*k
        E = ceil_div(R, L)
        assert E*k <= k*k
        assert L + E*k <= 2*k*k
        assert (k - 1)**3 < R + 1 <= k**3
        serial_cases += 1

    rng = random.Random(379)
    profile_cases = 0
    largest_K = 0
    for dimensions in range(1, 7):
        examples = [tuple([0] * dimensions), tuple([1] * dimensions)]
        examples += [tuple(rng.randrange(10**rng.randrange(1, 13)) for _ in range(dimensions))
                     for _ in range(500)]
        for movements in examples:
            switches = rng.randrange(max(1, sum(movements) + 1))
            K, sides = profile_budget(movements, switches)
            volume = math.prod(sides)
            assert K <= volume <= 2**dimensions * K
            threshold = math.isqrt(K)**3
            assert switches + 1 <= threshold
            assert all(h + 1 <= b * threshold for h, b in zip(movements, sides))
            visits = 1 + switches + sum(ceil_div(h, b) for h, b in zip(movements, sides))
            assert visits <= (dimensions + 2) * threshold
            budget = (dimensions + 3) * threshold
            k = math.isqrt(volume)
            if k*k < volume:
                k += 1
            L = k*k
            E = ceil_div(budget, L)
            # An explicit constant depending only on fixed dimension.
            cost = volume + L + E*k
            assert cost <= (2**(dimensions + 3) + 4*dimensions + 20) * K
            profile_cases += 1
            largest_K = max(largest_K, K)
    return {"serial_rounding_cases": serial_cases,
            "exact_movement_profile_construction_cases": profile_cases,
            "largest_profile_budget_K": largest_K}


def main() -> None:
    report = {
        "scope": "Finite verification of new reductions; imported evaluator is assumed.",
        "all_checks_passed": True,
        "replay": check_replay(),
        "weighted_paths": check_weighted_paths(),
        "offsets": check_offsets(),
        "parameters": check_parameters(),
    }
    output = Path(__file__).resolve().parent.parent / 'checks' / 'serial_memory_verification.json'
    output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
