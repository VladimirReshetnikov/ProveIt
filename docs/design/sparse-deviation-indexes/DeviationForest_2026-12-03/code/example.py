"""Run the exact 15-vertex example in the paper."""
from deviation_forest import CycleError, DeviationForest, StaticTree

base = StaticTree(15, [((v - 1)//2, v, 1) for v in range(1, 15)])
forest = DeviationForest(base)
forest.cut(1, 4)
forest.link(4, 6, 3)
forest.reweight(2, 5, 5)
assert forest.k == 3
assert forest.path_sum(8, 10) == 9
assert forest.size_report()['virtual_vertices'] == 6
print('Current support:', forest.k)
print('Path sum 8 -> 10:', forest.path_sum(8, 10))
print('Kernel:', forest.size_report())

try:
    forest.reset(1, 4)
except CycleError:
    print('Restoring (1,4) first is rejected: it would create a cycle.')
else:
    raise AssertionError('Cycle was not rejected')

scenario = forest.clone()
assert scenario.base is forest.base
scenario.reset(4, 6)  # Nonbaseline default is absence.
scenario.reset(1, 4)
scenario.reset(2, 5)
assert scenario.k == 0
assert scenario.path_sum(8, 10) == 4
assert scenario.size_report()['virtual_vertices'] == 1
assert forest.k == 3 and forest.path_sum(8, 10) == 9
print('Restored clone:', scenario.size_report())
print('Original scenario still has path sum:', forest.path_sum(8, 10))
