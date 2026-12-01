"""Finite checks for the binary cycle automata. Run with Python 3.9 or later."""

from collections import deque
from functools import lru_cache
from itertools import permutations


def require(condition, message):
    if not condition:
        raise AssertionError(message)


class CycleAutomaton:
    def __init__(self, h):
        self.h = h
        self.d = 2 * h + 1
        self.n = 2 * self.d
        self.full = (1 << self.n) - 1

    def step(self, mask, symbol):
        if symbol == "0":
            return ((mask << 1) & self.full) | (mask >> (self.n - 1))
        if symbol != "1":
            raise ValueError("A binary symbol is required")
        # Swap physical sites 0 and 2, delete the loop at 3, add 5 -> 7.
        moved = mask & ~((1 << 0) | (1 << 2) | (1 << 3))
        if mask & (1 << 0):
            moved |= 1 << 2
        if mask & (1 << 2):
            moved |= 1 << 0
        if mask & (1 << 5):
            moved |= 1 << 7
        return moved

    def run(self, mask, word):
        for symbol in word:
            mask = self.step(mask, symbol)
        return mask

    def adjacent_swap(self, i):
        return "0" * ((-2 * i) % self.n) + "1" + "0" * (2 * i)

    @lru_cache(maxsize=None)
    def permutation(self, target):
        """Synthesize the map input label i -> target[i] on the even sites."""
        position_labels = list(range(self.d))
        word = []
        for final_pos, label in enumerate(sorted(range(self.d), key=target.__getitem__)):
            pos = position_labels.index(label)
            while pos > final_pos:
                word.append(self.adjacent_swap(pos - 1))
                position_labels[pos - 1], position_labels[pos] = (
                    position_labels[pos], position_labels[pos - 1]
                )
                pos -= 1
        return "".join(word)

    @lru_cache(maxsize=None)
    def gate(self, kill, tail, head):
        targets = {kill: 1, tail: 2, head: 3}
        require(len(targets) == 3, "Gate labels must be distinct")
        remaining = iter(sorted(set(range(self.d)) - {1, 2, 3}))
        mapping = tuple(targets[i] if i in targets else next(remaining)
                        for i in range(self.d))
        inverse = tuple(mapping.index(i) for i in range(self.d))
        return (self.permutation(mapping) + "01" + "0" * (self.n - 1)
                + self.permutation(inverse))

    def relation_block(self, relation):
        # Entry (i,j) is bit i*h+j. Input bank is even labels 0,...,h-1.
        h = self.h
        scratch = self.d - 1
        gates = [self.gate(scratch, i, h + j)
                 for i in range(h) for j in range(h)
                 if relation & (1 << (i * h + j))]
        gates.extend(self.gate(i, scratch, h) for i in range(h))
        swap_banks = tuple(range(h, 2 * h)) + tuple(range(h)) + (scratch,)
        return "".join(gates) + self.permutation(swap_banks)


def exact_dfa_size(machine):
    """Construct all reachable subsets and minimize by partition refinement."""
    initial_mask = 1
    todo = deque([initial_mask])
    rows = {}
    while todo:
        mask = todo.popleft()
        if mask in rows:
            continue
        successors = tuple(machine.step(mask, c) for c in "01")
        rows[mask] = successors
        todo.extend(m for m in successors if m not in rows)
    partition = {m: int(bool(m & 1)) for m in rows}
    while True:
        names = {}
        refined = {}
        for mask, (left, right) in rows.items():
            key = partition[mask], partition[left], partition[right]
            refined[mask] = names.setdefault(key, len(names))
        if len(names) == len(set(partition.values())):
            return len(rows), len(names)
        partition = refined


def check_gates(machine):
    for kill, tail, head in permutations(range(machine.d), 3):
        gate = machine.gate(kill, tail, head)
        for label in range(machine.d):
            expected = 0 if label == kill else 1 << (2 * label)
            if label == tail:
                expected |= 1 << (2 * head)
            require(machine.run(1 << (2 * label), gate) == expected,
                    ("wrong conjugate gate", kill, tail, head, label))


def row_image(relation, h, i):
    return sum(1 << (2 * j) for j in range(h)
               if (relation >> (i * h + j)) & 1)


def check_relation_programs(machine):
    for relation in range(1 << (machine.h ** 2)):
        block = machine.relation_block(relation)
        for i in range(machine.h):
            actual = machine.run(1 << (2 * i), block)
            require(actual == row_image(relation, machine.h, i),
                    ("wrong compiled relation", machine.h, relation, i))


def check_words_with_padding(machine):
    h = machine.h
    relations = range(1 << (h * h))
    blocks = {r: machine.relation_block(r) for r in relations}
    padding = blocks[len(relations) - 1]
    require(machine.run(1, padding + padding) & 1, "Empty input must be live")
    for left in relations:
        for right in relations:
            middles = [j for j in range(h) if any(
                (left >> (i * h + j)) & 1 for i in range(h))]
            expected = any(row_image(right, h, j) for j in middles)
            actual = bool(machine.run(1, padding + blocks[left] + blocks[right]
                                      + padding) & 1)
            require(expected == actual, ("wrong padded word", left, right))


if __name__ == "__main__":
    for h in (2, 3):
        m = CycleAutomaton(h)
        check_gates(m)
        check_relation_programs(m)
        nrels = 1 << (h * h)
        print(f"h={h}: all {m.d*(m.d-1)*(m.d-2)} conjugate gates "
              f"and all {nrels} relation programs agree on singleton inputs.")
    check_words_with_padding(CycleAutomaton(2))
    print("h=2: empty input and all 256 two-relation words agree after padding.")
    for h in range(2, 6):
        m = CycleAutomaton(h)
        size = (1 << (m.d + 1)) - 3
        require(exact_dfa_size(m) == (size, size), ("DFA size mismatch", h))
        print(f"h={h}: subset construction and minimization both give {size} states.")
