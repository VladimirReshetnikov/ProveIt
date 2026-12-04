"""Small runnable example, including additive reconciliation of three inputs."""
from fractions import Fraction
import json
from drifttree import DriftArena

n = 1024
arena = DriftArena(n)
values = [((i * 131 + 17) ** 2 % 1009) - 500 for i in range(n)]
base = arena.from_values(values)

# Rebuild from explicit numerical values: there is no ancestry metadata.
adjusted = arena.from_values([x + 7 - 2 * i for i, x in enumerate(values)])
arena.reset_work()
certificate = base.affine_diff(adjusted)
comparison_work = arena.work.as_dict()
assert base.same_curvature(adjusted)
assert len(certificate) == 1
assert certificate[0].intercept == 7 and certificate[0].slope == -2

left = base.add_affine(100, 700, 17, -1)
right = base.add_affine(500, 900, -9, 2)
blended = left.blend(right, Fraction(2, 5))
selected = left.pointwise_min(right)
merged = arena.merge(base, left, right, conflict="base")
rebased = arena.affine_combine([base, left, right], [-1, 1, 1])
lv, rv = left.to_list(), right.to_list()
assert blended.to_list() == [Fraction(3, 5) * l + Fraction(2, 5) * r
                             for l, r in zip(lv, rv)]
assert selected.to_list() == [min(l, r) for l, r in zip(lv, rv)]
assert rebased.to_list() == [l + r - b for b, l, r in zip(values, lv, rv)]
assert base.to_list() == values

print(json.dumps({
    "n": n,
    "independent_affine_difference": "7 - 2*i",
    "comparison_work": comparison_work,
    "merge_conflict_intervals": merged.conflicts,
    "merge_conflict_count": merged.conflict_count,
    "checks": "blend, minimum, additive reconciliation, and retained base passed",
}, indent=2))
