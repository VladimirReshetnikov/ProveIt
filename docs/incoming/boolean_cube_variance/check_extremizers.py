"""Exact independent checks for the fourth-codimension extremizers.

Run with Python 3.10 or later. All probability calculations use fractions.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb


def kernel_vector(nodes):
    """A null vector of the four signed moment equations on five nodes.

    Use signed Vandermonde minors, with each minor computed directly as
    a product. A common sign leaves all probabilities unchanged.
    """
    cofactors = []
    for index, node in enumerate(nodes):
        remaining = nodes[:index] + nodes[index + 1:]
        determinant = 1
        for left, right in combinations(remaining, 2):
            determinant *= right - left
        cofactors.append((-1) ** (index + node) * determinant)
    if min(cofactors) < 0 < max(cofactors):
        return None
    return tuple(abs(value) for value in cofactors)


def variance(nodes, masses):
    total = sum(masses)
    first = sum(x * m for x, m in zip(nodes, masses))
    second = sum(x * x * m for x, m in zip(nodes, masses))
    return Fraction(second * total - first * first, total * total)


def canonical_shape(nodes):
    """Translate to minimum zero and identify the two reflections."""
    forward = tuple(node - nodes[0] for node in nodes)
    reverse = tuple(nodes[-1] - node for node in reversed(nodes))
    return min(forward, reverse)


def check_bounded_diameters():
    # The polytope has five equalities (normalization plus four moments).
    # At a vertex at most five masses are positive. Any <=4 signed
    # Vandermonde columns are independent, so exactly five are positive.
    # Every positive 5-node null vector normalizes to a vertex.
    print("D   vertices   min Var(Y)   supports attaining min")
    for diameter in range(4, 17):
        best = None
        minimizers = []
        vertices = 0
        for nodes in combinations(range(diameter + 1), 5):
            masses = kernel_vector(nodes)
            if masses is None:
                continue
            vertices += 1
            value = variance(nodes, masses)
            if best is None or value < best:
                best = value
                minimizers = [nodes]
            elif value == best:
                minimizers.append(nodes)

        even_span = 2 * (diameter // 2)
        predicted_value = Fraction(
            3 * (even_span - 3) * (even_span - 1), (2 * even_span - 5) ** 2
        )
        predicted_shape = canonical_shape((0, 1, 2, 3, even_span))
        assert best == predicted_value, (diameter, best, predicted_value)
        assert {canonical_shape(nodes) for nodes in minimizers} == {predicted_shape}
        print(f"{diameter:2}  {vertices:9}  {str(best):>11}  {len(minimizers):>5}")


def syndrome(raw):
    """Four-bit syndrome, low three bits XOR indices and high bit parity."""
    index_sum = 0
    for index in range(8):
        if raw >> index & 1:
            index_sum ^= index
    return ((raw.bit_count() % 2) << 3) | index_sum


def make_cell():
    counts = [10, 6, 3, 1, 0, 0, 1]
    fibers = [syndrome(raw) for raw in range(256)]
    assert Counter(fibers) == {label: 16 for label in range(16)}
    points = []
    for base in range(64):
        for raw, label in enumerate(fibers):
            if label < counts[base.bit_count()]:
                # Bits 0..5 are the base, 6..13 are the raw label,
                # and 14..21 are the coordinatewise complement of raw.
                points.append(base | (raw << 6) | ((raw ^ 255) << 14))
    assert len(set(points)) == len(points)
    return points


def walsh_numerator(points, coordinates, dimension):
    """Unnormalized Fourier coefficient complementary to 'coordinates'."""
    character_mask = (1 << dimension) - 1
    for coordinate in coordinates:
        character_mask ^= 1 << coordinate
    odd_count = sum((point & character_mask).bit_count() % 2 for point in points)
    return len(points) - 2 * odd_count


def check_concrete_cell():
    n = 22
    points = make_cell()
    layers = Counter(point.bit_count() for point in points)
    assert dict(layers) == {8: 160, 9: 576, 10: 720, 11: 320, 14: 16}
    value = variance(list(layers), [layers[y] for y in layers])
    assert value == Fraction(45, 49)
    count = 0
    for size in range(4):
        for coordinates in combinations(range(n), size):
            assert walsh_numerator(points, coordinates, n) == 0, coordinates
            count += 1
    assert count == sum(comb(n, j) for j in range(4)) == 1794
    witness = next(
        (subset, coefficient)
        for subset in combinations(range(n), 4)
        if (coefficient := walsh_numerator(points, subset, n)) != 0
    )
    print(f"Cell: dimension {n}, cardinality {len(points)}, layers {dict(sorted(layers.items()))}")
    print(f"Var(Y) = {value}, Var(H) = {4 * value}")
    print(f"Vanishing Walsh numerators above degree 18: {count}")
    print(f"Degree-18 witness omits bit positions {witness[0]} (zero based); "
          f"unnormalized numerator {witness[1]}")



def check_antipodal_cell():
    # Appending three ones to the 22-bit example and adjoining its
    # bitwise complements gives an explicit odd-dimensional cell.
    n = 25
    cube_mask = (1 << n) - 1
    face = [point | (7 << 22) for point in make_cell()]
    points = face + [cube_mask ^ point for point in face]
    assert len(set(points)) == len(points) == 3584
    layers = Counter(point.bit_count() for point in points)
    value = variance(list(layers), [layers[y] for y in layers])
    assert value == Fraction(27, 28)
    assert sum(y * count for y, count in layers.items()) == len(points) * 25 // 2
    # Precompute products as bit vectors, with one bit per row. Bitwise
    # XOR now evaluates a character simultaneously on all 3584 points.
    columns = [
        sum(((point >> i) & 1) << row for row, point in enumerate(points))
        for i in range(n)
    ]
    full_parity = 0
    for column in columns:
        full_parity ^= column

    def numerator(omissions):
        parity = full_parity
        for i in omissions:
            parity ^= columns[i]
        return len(points) - 2 * parity.bit_count()

    checks = 0
    for size in range(5):
        for omissions in combinations(range(n), size):
            assert numerator(omissions) == 0, omissions
            checks += 1
    witness = (0, 1, 2, 3, 22)
    assert numerator(witness) == 512
    print(f"Antipodal cell: dimension {n}, cardinality {len(points)}, "
          f"layers {dict(sorted(layers.items()))}")
    print(f"Var(Y) = {value}, Var(H) = {4 * value}")
    print(f"Vanishing Walsh numerators above degree 20: {checks}")
    print(f"Degree-20 witness omits bit positions {witness} (zero based); "
          f"unnormalized numerator {numerator(witness)}")


if __name__ == "__main__":
    check_bounded_diameters()
    check_concrete_cell()
    check_antipodal_cell()
