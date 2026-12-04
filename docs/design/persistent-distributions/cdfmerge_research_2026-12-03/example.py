"""A reusable consensus from three nearby versions, with exact counters."""
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent / "src"))
from cdfmerge import Arena, Stats, cdf_merge_with_objective

length = 30
arena = Arena(range(3 * length))
base = arena.build([1] * (3 * length))
branches = []
for factors in ((5, 1, 4), (3, 4, 3), (2, 6, 2)):
    version = base
    for block, factor in enumerate(factors):
        version = version.scale(block * length, (block + 1) * length, factor)
    branches.append(version)

stats = Stats()
answer = cdf_merge_with_objective(branches, stats=stats)
consensus = answer.version
assert consensus.total == 1
assert answer.wasserstein_objective == Fraction(229, 60)
print("Support:", arena.n)
print("Visited merge nodes:", stats.merge_visits)
print("Fresh immutable cores:", stats.allocated_cores)
print("Minimum mean W1:", answer.wasserstein_objective)
print("CDF at atom 44:", consensus.cdf(44))
print("Atom containing normalized mass 1/2:", consensus.select_mass(Fraction(1, 2)))

# The consensus is already an ordinary persistent version, directly editable.
next_version = consensus.scale(20, 40, Fraction(3, 2)).set(0, Fraction(1, 100))
assert consensus.total == 1  # the retained old version is unchanged
print("Edited consensus total:", next_version.total)
