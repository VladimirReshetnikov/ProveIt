"""The five-site worked example from the paper. Run with Python 3.9 or later."""
from inference import TreeBase
from online_overlay import OnlineOverlay

identity = [[1, 0], [0, 1]]
base = TreeBase(
    [-1, 0, 1, 2, 1],
    [[2, 1]] + [[1, 1]] * 4,
    [None, identity, [[1, 2], [1, 2]], identity, [[1, 1], [1, 0]]],
    101,
)
original = OnlineOverlay(base)
scenario = OnlineOverlay(base)
print("Base partition and root marginal", original.partition(), original.marginal(0))
scenario.set_unary(3, [0, 1])
print("Pin site 3 to state 1", scenario.partition(), scenario.marginal(0))
scenario.set_edge(4, identity)
print("Also replace edge (1,4)", scenario.partition(), scenario.marginal(0))
print("Unaffected scenario", original.partition())
scenario.reset_edge(4)
scenario.reset(3)
print("Restored partition and retained sites", scenario.partition(), sorted(scenario.nodes))
