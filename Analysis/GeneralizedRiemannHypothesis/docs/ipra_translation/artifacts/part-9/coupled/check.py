"""Compare the compressed reachable space with complete group/tuple enumeration."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod, comb
import random

from marked_wedges import (Span, Witness, act, indices, minors, reachable, recover,
                           square_tensor, witness_for_row)


def identity(v):
    return tuple(tuple(int(i == j) for j in range(v)) for i in range(v))


def cyclic(v):
    return tuple(tuple(int(i == (j+1) % v) for j in range(v)) for i in range(v))


def exhaustive(v, columns, group, n, budget, power):
    records = []
    for g_idx, g in enumerate(group):
        for x in columns:
            records.append((g_idx, act(g, x)))
    space = Span()
    for choice in combinations(records, n):
        if len({i for i, _ in choice}) <= budget:
            z = minors(v, [c for _, c in choice])
            space.add(Witness(z if power == 1 else square_tensor(z), ()))
    return space


def same_space(a, b):
    c = Span()
    for w in a.witnesses+b.witnesses:
        c.add(w)
    return len(a.rows) == len(b.rows) == len(c.rows)


def cyclic_group(v):
    return [tuple(tuple(int(i == (k+j) % v) for j in range(v)) for i in range(v))
            for k in range(v)]


def run():
    rnd = random.Random(2927)
    cases = records = 0
    for v, t, n in ((3, 2, 2), (4, 2, 3), (4, 3, 2)):
        group = cyclic_group(v)
        for trial in range(5):
            columns = [tuple(Q(rnd.randint(-2, 2), rnd.randint(1, 3)) for _ in range(v))
                       for j in range(t)]
            if trial == 0:
                columns[-1] = columns[0]
            for power, budget in product((1, 2), (1, 2)):
                a = reachable(v, columns, [cyclic(v)], n, budget, power)
                b = exhaustive(v, columns, group, n, budget, power)
                assert same_space(a, b)
                for w in a.witnesses:
                    z = recover(v, columns, [cyclic(v)], w)
                    assert w.vector == (z if power == 1 else square_tensor(z))
                    assert len(w.blocks) <= budget
                    records += 1
                cases += 1
    print(f"Full enumeration agrees in {cases} rational cases; {records} retained labelled records reconstructed.")

    # Two independent tests pass, but they force incompatible labels.
    columns = identity(2)
    first = reachable(2, columns, [], 1, 1)
    both = reachable(2, columns, [], 1, 1, 2)
    assert all(witness_for_row(first, row) for row in columns)
    cross = (0, 1, 0, 0)
    assert not witness_for_row(both, cross)
    both = reachable(2, columns+((1, 1),), [], 1, 1, 2)
    w = witness_for_row(both, cross)
    assert w.blocks == (((), (2,)),)
    print("Requiring the same label rejects the two coordinate lines and accepts the added (1,1) column.")

    # In a rational representation of C4, one block can give a coordinate
    # plane only at neighbouring indices. The optimum changes with the budget.
    v, n = 4, 2
    grades = (Q(1), Q(9), Q(1), Q(16))
    rows = indices(v, n)
    # Reverse the order to an increasing-price global flag by permutation.
    # Columns and actions below are in the original cyclic coordinates.
    order = tuple(sorted(range(v), key=lambda i: grades[i]))
    flag_rows = [tuple(sorted((order[i], order[j]))) for i,j in rows]
    labels = (identity(v)[0], identity(v)[1])
    for budget, expected in ((1,16), (2,144)):
        a = reachable(v, labels, [cyclic(v)], n, budget)
        scored = [(prod(grades[i] for i in idx), idx) for idx in flag_rows
                  if any(w.vector[rows.index(idx)] for w in a.witnesses)]
        cost, idx = max(scored)
        assert cost == expected
        w = next(w for w in a.witnesses if w.vector[rows.index(idx)])
        assert recover(v, labels, [cyclic(v)], w) == w.vector
        print(f"C4 exact maximum grade product, budget {budget}: {cost}; selected blocks {w.blocks}.")


if __name__ == "__main__":
    run()
