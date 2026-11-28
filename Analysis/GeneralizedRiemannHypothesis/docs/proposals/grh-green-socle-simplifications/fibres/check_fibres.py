"""Exact checks of the integral rectangular basis, restriction and norm claims."""
from itertools import product
from math import prod
from random import Random

def main():
    rng = Random(16447)
    boxes_checked = 0
    reconstructions = 0
    for order, axes in [(1, 0), (1, 2), (2, 3), (3, 2), (4, 3), (6, 2)]:
        grid = list(product(range(order), repeat=axes))
        interior = list(product(range(1, order), repeat=axes))
        assert len(interior) == (order - 1) ** axes
        columns = {}
        for point in interior:
            column = [prod(int(y == x) - int(y == 0) for x, y in zip(point, cell)) for cell in grid]
            assert all(c in (-1, 0, 1) for c in column)
            assert sum(c != 0 for c in column) == 2 ** axes
            assert [column[grid.index(cell)] for cell in interior] == [int(cell == point) for cell in interior]
            columns[point] = column
            boxes_checked += 1
        for modulus in (0, 2, 4, 7):
            def normalize(value):
                return value % modulus if modulus else value
            for _ in range(6):
                coefficients = {p: normalize(rng.randrange(-10,11)) for p in interior}
                array = {cell: normalize(sum(coefficients[p] * columns[p][i] for p in interior))
                         for i, cell in enumerate(grid)}
                assert all(array[p] == coefficients[p] for p in interior)
                extension = coefficients.copy()
                for cell in sorted(grid, key=lambda c: c.count(0)):
                    if 0 not in cell:
                        continue
                    i = cell.index(0)
                    extension[cell] = normalize(-sum(extension[cell[:i] + (a,) + cell[i+1:]]
                                                 for a in range(1,order)))
                assert extension == array
                for i in range(axes):
                    for cell in grid:
                        assert normalize(sum(array[cell[:i] + (a,) + cell[i+1:]]
                                             for a in range(order))) == 0
                reconstructions += 1
    print(f"{boxes_checked} integral basis columns; {reconstructions} exact reconstructions; all checks pass.")

if __name__ == "__main__":
    main()
