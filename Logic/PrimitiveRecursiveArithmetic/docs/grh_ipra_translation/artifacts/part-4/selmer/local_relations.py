"""Compare the source's integral-relation test and the finite precision lift."""

from itertools import product


def values_with_denominator(rows, prime, precision, loss):
    modulus = prime ** (precision + loss)
    denominator = prime**loss
    candidate_modulus = prime**precision
    images = set()
    for b in product(range(modulus), repeat=len(rows[0])):
        values = [sum(x * y for x, y in zip(row, b, strict=True)) % modulus
                  for row in rows]
        if all(value % denominator == 0 for value in values):
            images.add(tuple((value // denominator) % candidate_modulus for value in values))
    return images


def main():
    correct = (1, 0, 1)
    results = []
    for coefficient in (1, 2):
        rows = [(5, 0), (0, 1), (5 * coefficient, 1)]
        lifted = values_with_denominator(rows, prime=5, precision=1, loss=1)
        # r_1 and r_2 are independent over Q_5 and r_3 = coefficient*r_1+r_2.
        direct = {(x, y, (coefficient * x + y) % 5)
                  for x, y in product(range(5), repeat=2)}
        naive = values_with_denominator(rows, prime=5, precision=1, loss=0)
        assert lifted == direct
        assert len(lifted) == 25 and len(naive) == 5
        assert (correct in lifted) == (coefficient == 1)
        assert correct not in naive
        results.append(naive)
    assert results[0] == results[1]
    print('Both exact affine relation planes recovered at precision 25.')
    print('Their precision-5 column images coincide and have only five elements.')


if __name__ == '__main__':
    main()
