"""Small exact examples; run from any working directory."""
from projective import PrimeField, transform
from rope import MobiusRope
from static_index import StaticProjectiveLCE
from registration import register, SearchStats


def main():
    field = PrimeField(101)
    data = (None, 0, 1, 2, 2, 0, 7, 11, 0, 9)
    matrix = (2, 1, 1, 1)
    image = transform(data, matrix, field)
    arena = MobiusRope(field)
    source = arena.make(data)
    target = arena.act(source, matrix)
    assert arena.values(source) == data
    assert arena.equal(source, target)
    frozen = StaticProjectiveLCE([data, image], field)
    length, recovered = frozen.matching_prefix(0, 0, 1, 0)
    assert length == len(data)
    assert transform(data, recovered, field) == image
    damaged = list(image)
    damaged[4], damaged[8] = 19, 23
    stats = SearchStats()
    answer = register(arena, source, arena.make(damaged), 2, stats=stats)
    assert answer is not None
    print("Original version:", data)
    print("Projective image:", image)
    print("Frozen matching prefix:", length)
    print("Recovered matrix:", recovered)
    print("Frozen raw LCE calls:", frozen.last_raw_calls)
    print("Two-outlier registration:", answer)
    print("Search counters:", stats)
    print("All demo assertions passed.")


if __name__ == "__main__":
    main()
