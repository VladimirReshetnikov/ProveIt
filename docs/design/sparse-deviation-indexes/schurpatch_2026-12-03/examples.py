"""Two small exact examples; run with `python3 examples.py`."""

from fractions import Fraction
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent / "src"))
from schurpatch import ElectricalVersion, TreePrecision

base = ElectricalVersion.from_tree(9, ((i, i + 1, 1) for i in range(8)))
shortcut = base.with_conductance(0, 8, 1)
alternative = base.with_conductance(2, 6, Fraction(1, 2))
print("Original path R(0,8):", base.resistance(0, 8))
print("First branch R(0,8):", shortcut.resistance(0, 8))
print("Second branch R(0,8):", alternative.resistance(0, 8))
print("Spanning-tree weight after unit shortcut:", shortcut.spanning_tree_weight)
print("Hypothetical R(1,7) after removing edge (3,4):",
      shortcut.hypothetical_resistance(1, 7, 3, 4, 0))
restored = shortcut.restore_edge(0, 8)
print("Restored deviations / core vertices:", restored.index.k, restored.index.core_size)

prior = TreePrecision([2, 3, 2], [(0, 1, -1), (1, 2, -1)]).empty()
observed = prior.add_block([2], [[4]])
loop = observed.add_block([0, 2], [[1, -1], [-1, 1]])
print("Prior covariance (0,2):", prior.covariance(0, 2))
print("With observation and additional coupling:", loop.covariance(0, 2))
print("Precision determinant:", loop.determinant)
