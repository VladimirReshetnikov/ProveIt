"""Exact rational examples for the lower-tail criterion and generator-word selection.

Run with Python 3 and SymPy >= 1.11.  The example's PSD certificate is checked
by rational diagonal dominance; the extraction uses the actual column labels.
"""
from math import comb
from sympy import Matrix, Rational as R, eye, zeros


def frobenius_sq(matrix):
    return sum(entry**2 for entry in matrix)


def dominates_zero(matrix):
    """Sufficient rational certificate for a real symmetric matrix."""
    return matrix == matrix.T and all(
        matrix[i, i] >= sum(abs(matrix[i, j]) for j in range(matrix.cols) if j != i)
        for i in range(matrix.rows)
    )


def plan_moments(seed, generators, length):
    moments = [seed]
    for _ in range(length):
        current = moments[-1]
        neighbors = sum((g * current * g.T for g in generators), zeros(seed.rows))
        moments.append((current + neighbors / len(generators)) / 2)
    return moments


def uncovered(columns, size):
    if not columns:
        return eye(size)
    matrix = Matrix.hstack(*columns)
    gram = matrix.T * matrix
    return eye(size) - matrix * gram.inv() * matrix.T


def choose_word(projection, moments, generators):
    """Derandomize the lazy generator walk by conditional expectation."""
    word = []
    prefix = eye(projection.rows)
    options = [eye(projection.rows)] + generators
    previous = (projection * moments[-1]).trace()
    for height in reversed(range(len(moments) - 1)):
        scores = [
            (projection * prefix * option * moments[height]
             * option.T * prefix.T).trace()
            for option in options
        ]
        choice = max(range(len(options)), key=scores.__getitem__)
        assert scores[choice] >= previous
        previous = scores[choice]
        prefix = prefix * options[choice]
        if choice:
            word.append(choice)
    return word, prefix, previous


def pivot_block(old, block, count):
    """Return original column indices and their successive residual lengths squared."""
    selected, gains, residual = [], [], uncovered(old, block.rows)
    for _ in range(count):
        diagonal = [
            (block[:, j].T * residual * block[:, j])[0] for j in range(block.cols)
        ]
        j = max((j for j in range(block.cols) if j not in selected), key=diagonal.__getitem__)
        assert diagonal[j] > 0
        selected.append(j)
        gains.append(diagonal[j])
        column = residual * block[:, j]
        residual -= column * column.T / diagonal[j]
    return selected, gains


def tail_and_words():
    # e_6 is invisible; the five moving coordinates share a fixed e_0 component.
    size, source_dim, stopping, length = 7, 1, 3, 24
    shift = zeros(size)
    shift[0, 0] = shift[6, 6] = 1
    for j in range(1, 6):
        shift[1 + j % 5, j] = 1
    sign = Matrix.diag(1, -1, -1, -1, -1, -1, 1)
    generators = [shift, shift.T, sign]
    for g in generators:
        assert g * g.T == eye(size)
    seed_columns = eye(size)[:, 0] + eye(size)[:, 1]
    regularizer = R(1, 10)
    ridge = seed_columns * (seed_columns.T * seed_columns + regularizer * eye(1)).inv() * seed_columns.T
    moments = plan_moments(ridge, generators, length)
    averaged = (R(size, source_dim) * moments[-1])
    floor = R(3, 5)
    slack = zeros(size)
    slack[6, 6] = floor
    lower_k = size // stopping + 1
    assert dominates_zero(slack) and dominates_zero(averaged + slack - floor * eye(size))
    assert lower_k * floor - slack.trace() >= R(2, 5) * lower_k
    # Compare the book's projector-variance test, using the exact group average.
    orbit_mean = Matrix.diag(R(7, 2), *[R(7, 10)]*5, 0)
    variance = frobenius_sq(orbit_mean - eye(size))
    assert variance > R(9 * size, 25 * stopping)
    selected, words = [], []
    while (size - len(selected)) * stopping > size:
        k = size - len(selected)
        q = R(2 * source_dim * k, 5 * size)
        number = int(q.ceiling())
        word, g, score = choose_word(uncovered(selected, size), moments, generators)
        assert score >= q - R(1, 20 * size)
        block = g * seed_columns
        indices, gains = pivot_block(selected, block, number)
        for j, gain in enumerate(gains):
            bound = R(number - j, block.cols - j) * regularizer / (10 * size * source_dim)
            assert gain >= bound
        selected.extend(block[:, i] for i in indices)
        words.append(word)
    gram = Matrix.hstack(*selected).T * Matrix.hstack(*selected)
    assert gram.det() > 0 and len(words) == 5
    print("7-dimensional model.  Missing coordinate 6.  Stopping threshold K=3.")
    print("Projector variance:", variance, "; earlier permitted:", R(9 * size, 25 * stopping))
    print("Finite lower-tail certificate: length", length, "; w =", floor, "; k0 =", lower_k)
    print("Selected words (1=shift, 2=inverse, 3=sign; lazy letters omitted):", words)
    print("Selected rank:", len(selected), "; full Gram determinant:", gram.det())


def repeated_column_test():
    block = Matrix([[1, 1, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0],
                    [0, 0, 0, 0, 2, 0], [0, 0, 0, 0, 0, 1]])
    old = [Matrix([1, 0, 0, 0])]
    selected, gains = pivot_block(old, block, 3)
    assert selected == [4, 2, 5]
    assert gains == [4, 1, 1]
    full = Matrix.hstack(*(old + [block[:, i] for i in selected]))
    assert (full.T * full).det() == 4
    assert 4 >= R(1, comb(block.cols, 3))
    print("Previously covered column and repeated labels: picks", selected,
          "; residuals squared", gains)


def correlation_only_test():
    # Three target dimensions but just two walk words, each with one column.
    # The generator is an involution.  Its label 1 swaps e0,e1, while e2
    # is invisible.  Only the pairing for the two group elements is used.
    size, first_missing, ridge, floor = 3, 2, R(1, 2), 1
    pair = {0: 1, 1: 0}
    words = [0, 1]
    # The equal weights are 1/2 and V*V = 1/(1+ridge).
    dual = Matrix([[size * R(1, 2) * pair[g ^ h] / (1 + ridge)
                    for h in words] for g in words])
    slack = zeros(len(words))
    assert dual == eye(2)
    assert dominates_zero(slack) and dominates_zero(slack - dual + floor * eye(2))
    bound = dual.trace() - (size - first_missing) * floor - slack.trace()
    assert bound == 1 and bound >= R(2, 5) * first_missing
    # With old column at word 0, the residual Grams for the candidate words.
    residual = [pair[0] - R(pair[g]**2, pair[0]) for g in words]
    scores = [value / (1 + ridge) for value in residual]
    assert scores == [0, R(2, 3)]
    print("Dual test: 2-by-2 Gram, v=3, bottom-two certificate", bound,
          "; correlation-only branch scores", scores)


if __name__ == "__main__":
    tail_and_words()
    repeated_column_test()
    correlation_only_test()
