"""Check scalar budgets for the one-sided finite contour argument with exact rationals.

Running this file verifies only the bounds displayed here. The analytic identities
and the lower margin for the regularized Dirichlet functions are mathematical inputs.
"""
from fractions import Fraction as F


def main():
    outer, inner = F(63, 32), F(117, 64)
    small_boundary, large_boundary = F(123, 64), F(77, 40)
    point_radius = F(233, 128)
    assert F(53, 16) < point_radius**2 and point_radius < inner
    assert small_boundary - point_radius > F(1, 10)
    count_local = outer / (outer - large_boundary)
    count_inside = outer / (outer - inner)
    assert count_local == 45 and count_inside == 14
    regular_local = 2 * large_boundary * 100 + 10 * count_local
    assert regular_local < 850

    width = F(1, 8)
    assert F(16, 1) / width < 12**2
    vertical_mean = 850 + 12 * count_local + 2
    assert vertical_mean < 1400
    h_area = F(7, 4)
    assert 16 * h_area < F(11, 2)**2
    horizontal_mean = 850 * h_area + F(11, 2) * count_local + h_area
    assert horizontal_mean < 1800

    # Use log H <= L/2, d_H <= 3L, log 2 < 1, and L >= 8.
    sum_factor = 3 + F(54, 8) + F(32, 8**2)
    assert sum_factor == F(41, 4)
    assert 100 * F(3, 5)**8 > 1
    vertical_cost = F(2800, 3) * F(3, 5) * sum_factor
    residue_cost = 2 * count_inside * F(9, 8) * sum_factor
    assert vertical_cost == 5740 and residue_cost < 323
    # h log Y + h/2 + 2, divided by sqrt(y) L^2 (sqrt(y) >= 10).
    residual_cost = F(11, 10) / 8 + F(11, 20 * 8**2) + F(2, 10 * 8**2)
    assert vertical_cost + residue_cost + residual_cost < 6500
    assert 6500 * F(7, 2) * 2 + 1 == 45501 < 4000 * 16
    print("Local root caps:", count_local, count_inside)
    print("Per-character left integral cap:", vertical_cost)
    print("Per-character residue cap:", residue_cost)
    print("Remaining allowances fit below 6500 per character.")
    print("Binary dyadic cost fits below 45501*m*sqrt(n)*L^2.")


if __name__ == "__main__":
    main()
