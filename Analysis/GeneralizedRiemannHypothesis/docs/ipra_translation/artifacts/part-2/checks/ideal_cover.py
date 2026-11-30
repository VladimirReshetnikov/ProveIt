"""Exact simultaneous finite-place cover on a presented list of ideal bases.

Coordinates are columns in an integral basis starting with 1. Input ideals are
assumed certified over the stated ring of integers. This final linear test
uses only their additive lattices, so its algorithm works at any degree.
"""
from dataclasses import dataclass
from math import gcd
import json


def bezout(a, b):
    """Return a positive gcd and two coefficients for signed integers."""
    r, s, t = abs(a), 1, 0
    other, u, v = abs(b), 0, 1
    while other:
        q = r // other
        r, other = other, r - q * other
        s, u = u, s - q * u
        t, v = v, t - q * v
    return r, s if a >= 0 else -s, t if b >= 0 else -t


def solve_columns(rows, rhs):
    """Solve A x = b over Z by invertible column operations.

    The active columns span the kernel of all earlier rows in the transformed
    coordinates. A failed divisibility test is definitive.
    """
    height, width = len(rows), len(rows[0])
    cols = [list(col) for col in zip(*rows)]
    change = [[int(i == j) for i in range(width)] for j in range(width)]
    remain = list(rhs)
    answer = [0] * width
    active = 0
    for i in range(height):
        pivot = next((j for j in range(active, width) if cols[j][i]), None)
        if pivot is None:
            if remain[i]:
                return None
            continue
        for array in (cols, change):
            array[active], array[pivot] = array[pivot], array[active]
        for j in range(active + 1, width):
            a, b = cols[active][i], cols[j][i]
            if not b:
                continue
            g, u, v = bezout(a, b)
            for array in (cols, change):
                c, d = array[active], array[j]
                array[active] = [u * x + v * y for x, y in zip(c, d)]
                array[j] = [(-b // g) * x + (a // g) * y for x, y in zip(c, d)]
        pivot_value = cols[active][i]
        if remain[i] % pivot_value:
            return None
        multiple = remain[i] // pivot_value
        remain = [r - multiple * x for r, x in zip(remain, cols[active])]
        answer = [r + multiple * x for r, x in zip(answer, change[active])]
        active += 1
    assert all(sum(x * y for x, y in zip(row, answer)) == v for row, v in zip(rows, rhs))
    return answer


@dataclass(frozen=True)
class Candidate:
    modulus_norm: int
    ideals: tuple  # each square matrix uses ordinary row display, i.e. ideal basis in columns


def system(menu, budgets):
    if not menu or not budgets or any(b <= 0 for b in budgets):
        raise ValueError("positive budgets and a nonempty menu are required")
    degree = len(menu[0].ideals[0])
    if not degree:
        raise ValueError("degree must be positive")
    blocks = len(budgets) + 1  # variables v with u=norm*v, followed by ideal membership vectors
    width = len(menu) * blocks * degree
    rows, rhs = [], []
    for coord in range(degree):
        row = [0] * width
        for t, twist in enumerate(menu):
            row[t * blocks * degree + coord] = twist.modulus_norm
        rows.append(row)
        rhs.append(int(coord == 0))
    for t, twist in enumerate(menu):
        if twist.modulus_norm <= 0 or len(twist.ideals) != len(budgets):
            raise ValueError("malformed candidate")
        offset = t * blocks * degree
        for i, (ideal, bound) in enumerate(zip(twist.ideals, budgets)):
            if len(ideal) != degree or any(len(r) != degree for r in ideal):
                raise ValueError("ideal basis has the wrong dimension")
            for coord, ideal_row in enumerate(ideal):
                row = [0] * width
                row[offset + coord] = bound * twist.modulus_norm
                start = offset + (1 + i) * degree
                row[start:start + degree] = [-x for x in ideal_row]
                rows.append(row)
                rhs.append(0)
    return rows, rhs


def check_witness(menu, budgets, solution):
    rows, rhs = system(menu, budgets)
    return (isinstance(solution, list) and len(solution) == len(rows[0])
            and all(type(z) is int for z in solution)
            and all(sum(x * y for x, y in zip(r, solution)) == b for r, b in zip(rows, rhs)))


def cover(menu, budgets):
    rows, rhs = system(menu, budgets)
    solution = solve_columns(rows, rhs)
    if solution is not None:
        assert check_witness(menu, budgets, solution)
    return solution


def gaussian_ideal(a, b):
    """Basis of (a+bi) as an additive subgroup of Z[i]."""
    return ((a, -b), (b, a))


def run():
    left = gaussian_ideal(2, 1)
    right = gaussian_ideal(2, -1)
    unit = gaussian_ideal(1, 0)
    split = [Candidate(1, (left, left)), Candidate(1, (right, right))]
    crossed = [Candidate(1, (left, right)), Candidate(1, (right, left))]
    witness = cover(split, [1, 1])
    assert witness is not None
    broken = witness.copy()
    broken[0] += 1
    assert not check_witness(split, [1, 1], broken)
    assert cover(crossed, [1, 1]) is None
    for i in (0, 1):
        partial = [Candidate(t.modulus_norm, (t.ideals[i],)) for t in crossed]
        assert cover(partial, [1]) is not None
    good = [v for v in range(1, 12) if cover(crossed, [v, 1]) is not None]
    assert good == [5, 10]
    # A twist with nontrivial modulus is unavailable at every prime dividing it.
    assert cover([Candidate(5, (unit,)), Candidate(1, (left,))], [1]) is None
    assert cover([Candidate(5, (unit,)), Candidate(1, (left,))], [5]) is not None
    # The contracted ideal (1+i)^d at d=1,2,3,4 has rational exponent ceil(d/2).
    powers = [(1, 1), (0, 2), (-2, 2), (-4, 0)]
    for power, z in enumerate(powers, 1):
        price = 2 ** ((power + 1) // 2)
        assert next(b for b in range(1, 9) if cover([Candidate(1, (gaussian_ideal(*z),))], [b])) == price
    # Over Z compare the solver with the simple gcd/lcm criterion.
    from math import lcm
    from itertools import product
    count = 0
    for a, b, c, d in product(range(1, 6), repeat=4):
        menu = [Candidate(2, (((a,),), ((b,),))), Candidate(3, (((c,),), ((d,),)))]
        for budget in [(1, 1), (2, 3), (4, 5)]:
            def obstruction(n, x, y):
                return lcm(n, x // gcd(budget[0], x), y // gcd(budget[1], y))
            expected = gcd(obstruction(2, a, b), obstruction(3, c, d)) == 1
            assert (cover(menu, budget) is not None) == expected
            count += 1
    print("Gaussian split-prime cover, incompatible stages, modulus and ramification controls passed.")
    print("Positive split-prime certificate (variables in system() order):", json.dumps(witness))
    print("Admissible first budgets 1..11 with second budget 1:", good)
    print("Independent rational gcd/lcm comparisons:", count)


if __name__ == "__main__":
    run()
