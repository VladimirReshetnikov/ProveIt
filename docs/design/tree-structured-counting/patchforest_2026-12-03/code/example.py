#!/usr/bin/env python3
"""The small exact noncommutative example from Appendix B."""
from patchfold import PatchFold


def multiply(a, b):
    return tuple(tuple(sum(a[i][t] * b[t][j] for t in range(2))
                       for j in range(2)) for i in range(2))


I = ((1, 0), (0, 1))
O = ((0, 0), (0, 0))
A = ((1, 1), (0, 1))
B = ((1, 0), (1, 1))
index = PatchFold((A, O, B, I), multiply, I)
base = index.empty()
parent = index.set(base, 1, I)
child = index.set(index.fork(parent), 0, I)
restored = index.copy_interval(destination=child, source=base, left=0, right=2)
assert index.fold(base) == O
assert index.fold(parent) == ((2, 1), (1, 1))
assert index.fold(child) == B
assert index.fold(restored) == O
assert [v.support_size for v in (base, parent, child, restored)] == [0, 1, 2, 0]
for name, version in [('base', base), ('parent', parent), ('child', child), ('restored', restored)]:
    print(name, 'support =', version.support_size, 'fold =', index.fold(version))
