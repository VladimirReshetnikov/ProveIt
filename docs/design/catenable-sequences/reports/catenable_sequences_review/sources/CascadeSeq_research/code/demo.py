"""Small, directly checkable examples of CascadeSeq's snapshot semantics."""
import math
from context_rope import Rope
from jet_actions import JetActions
from semilattice_actions import SemilatticeActions


def main():
    minimum = SemilatticeActions(min, math.inf, "minimum")
    original = Rope.from_values(minimum, [9, 5, 8, 3, 7])
    prefix = original.apply(minimum.prefix())
    assert prefix.to_list() == [9, 5, 5, 3, 3]
    left, right = prefix.split(2)
    assert right.to_list() == [5, 3, 3]
    edited = prefix.set(0, 1)
    assert edited.to_list() == [1, 5, 5, 3, 3]
    assert original.to_list() == [9, 5, 8, 3, 7]
    print("Prefix minimum:", prefix.to_list())
    print("After splitting:", left.to_list(), right.to_list())
    print("Snapshot edit:", edited.to_list())

    policy = JetActions(2)
    events = Rope.from_values(policy, [policy.element((u, 0, 0)) for u in (2, 3, 1, 4)])
    totals = events.apply(policy.replace_with_scan(1, 0))
    integrated = totals.apply(policy.replace_with_scan(2, 1))
    assert integrated.to_list() == [(2, 2, 2), (3, 5, 7), (1, 6, 13), (4, 10, 23)]
    assert integrated.slice(2, 4).to_list() == [(1, 6, 13), (4, 10, 23)]
    assert integrated.reverse().get(0) == (4, 10, 23)
    assert events.get(3) == (4, 0, 0)
    print("Amount, prefix amount, integrated prefix:", integrated.to_list())
    print("Right half keeps previous carry:", integrated.slice(2, 4).to_list())
    print("Reversed first record:", integrated.reverse().get(0))
    print("Original remains:", events.to_list())


if __name__ == "__main__":
    main()
