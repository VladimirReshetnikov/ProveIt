#!/usr/bin/env python3
"""Two short examples of persistent sample transport."""
from random import Random
from rank_transport import Arena, refresh, sample_uniform


def main():
    # One possible realized sample; exact equal-size transport is deterministic.
    arena = Arena(4)
    a = arena.assign(arena.empty, 0, 8)
    b = arena.assign(arena.empty, 3, 11)
    s = arena.from_items([1, 4, 6])
    result = refresh(arena, a, b, s)
    print("Illustrative old sample:", list(arena.items(s)))
    print("Illustrative new sample:", list(arena.items(result.root)))
    print("Removed / added:", result.removed, result.added)
    print("Fresh random draws:", result.stats.rng_draws)

    # A reproducible uniform initial sample and a compact bulk replacement.
    large = Arena(16)
    a = large.assign(large.empty, 0, 32768)
    b = large.assign(a, 0, 259, False)
    b = large.assign(b, 32768, 33027, True)
    s = sample_uniform(large, a, 256, Random(12345))
    bridge = large.compile_difference(a, b)
    result = refresh(large, a, b, s, difference=bridge)
    print("Uniform sample size:", large.count(result.root))
    print("Changed sample members:", result.replacements)
    print("Refresh tree visits:", result.stats.structural_visits)
    print("Original sample size remains:", large.count(s))


if __name__ == "__main__":
    main()
