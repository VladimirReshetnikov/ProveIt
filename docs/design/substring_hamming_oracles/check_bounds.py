"""Recompute the paper's exponents. Run with Python 3.11+; stdout is JSON."""

from decimal import Decimal, localcontext
from fractions import Fraction
import json


def rational_record(value):
    return {
        "exact": str(value),
        "decimal": format(Decimal(value.numerator) / Decimal(value.denominator), ".12f"),
    }


def entropy(x):
    return -x * x.ln() - (1 - x) * (1 - x).ln()


def general_tradeoff_example():
    # K=2: x is the target query cost, B=H=x^2 and D=x^4.
    # The strict margins absorb AF-F16's logarithmic query factors.
    k = Decimal(2)
    theta = Decimal(1) / 20
    c = Decimal(1 + 9 * 4**6)
    log4 = Decimal(4).ln()
    gamma = theta * ((c - 1) / 9).ln() / log4
    q = (entropy(theta) + theta * Decimal(9).ln()) / log4
    threshold = log4 / (
        c * Decimal(10).ln() - c * entropy(1 / c) / 2
        - (c - 1) * Decimal(3).ln() + gamma * log4
    )
    # Choose epsilon inside the open AF-F16 interval. For x=n^eta,
    # D <= (n/x)^epsilon follows from 2*K*eta <= epsilon*(1-eta).
    epsilon = threshold / 2
    eta = epsilon / (4 * k + epsilon)
    assert 2 * k * q < 1
    assert 1 + 2 * k * gamma > k
    assert 2 * k * eta < epsilon * (1 - eta)
    assert 2 * k * eta < Decimal(".172") * (1 - k * eta)
    values = {"theta": theta, "c": c, "q": q, "gamma": gamma,
              "R_c": threshold, "epsilon": epsilon, "eta": eta}
    return {name: format(value, ".14f") for name, value in values.items()}


def rectangular_exponent(first, second, third):
    """A04, with the three dimensions ordered from largest to smallest."""
    x, y, z = sorted((first, second, third), reverse=True)
    correction = max(0, (x + y) * z - x * y)
    return x + y + correction**2 / (4 * x * y * z)


def a04_bounds():
    # An x^4 by x^4 tile with inner width x^2 has exponent 8 in x.
    # For x <= n^(1/5), both n/x and m (m >= n) fit this tile size.
    tile = Fraction(4)
    assert rectangular_exponent(tile, tile, Fraction(2)) == 2 * tile
    budget = Fraction(1, 5)
    assert tile * budget == 1 - budget

    # At preprocessing n^(7/4), leave positive exponent slack for A04.
    beta = Fraction(2, 7)
    light_saving = Fraction(1, 4)
    matched_cost = 2 - light_saving
    dense_cost = rectangular_exponent(Fraction(1), 1 - beta, beta + light_saving)
    assert beta + light_saving == Fraction(15, 28)
    assert dense_cost == Fraction(256, 147)
    assert matched_cost - dense_cost == Fraction(5, 588)
    assert 2 - beta == Fraction(12, 7)
    assert 2 * light_saving == Fraction(1, 2)

    # With B=n^(1/3), H=n^lambda and z=1/3+lambda, balance light cost
    # n^(2-lambda) against the full rectangular product. The resulting
    # equation is 49*z^2 - 36*z + 4 = 0. Verify z=u+v*sqrt(2) exactly.
    u, v = Fraction(18, 49), Fraction(8, 49)
    assert 49 * (u**2 + 2 * v**2) - 36 * u + 4 == 0
    assert (98 * u - 36) * v == 0
    assert u - Fraction(1, 3) == Fraction(5, 147)
    assert v == Fraction(24, 147)
    one = Decimal(1)
    query = one / 3
    a = one - query
    sqrt2 = Decimal(2).sqrt()
    lam = (5 + 24 * sqrt2) / 147
    z = query + lam
    assert a / 2 < z < a and (1 + a) * z > a
    assert abs(rectangular_exponent(one, a, z) - (2 - lam)) < Decimal("1e-65")
    assert query < 2 * lam and 2 - query < 2 - lam

    # An alternative, slower construction tiles the long outer dimension.
    slab_lam = sqrt2 / 6
    slab_z = query + slab_lam
    slab_cost = one - a + rectangular_exponent(a, a, slab_z)
    assert abs(slab_cost - (2 - slab_lam)) < Decimal("1e-65")
    assert 2 - lam < slab_cost
    return {
        "flat_tiles_maximum_query_exponent_in_n": rational_record(budget),
        "matched_seven_fourths_preprocessing": {
            "preprocessing_exponent_in_n": rational_record(matched_cost),
            "query_exponent_in_n": rational_record(beta),
            "dense_product_exponent_limit": rational_record(dense_cost),
            "slack_for_dense_product": rational_record(matched_cost - dense_cost),
            "retained_space_exponent_in_n": rational_record(2 - beta),
            "CPM_general_query_exponent_in_n": rational_record(2 * light_saving),
        },
        "cube_root_query": {
            "query_exponent_in_n": rational_record(Fraction(1, 3)),
            "lambda": {"exact": "(5+24*sqrt(2))/147", "decimal": format(lam, ".12f")},
            "preprocessing_exponent_limit": {
                "exact": "(289-24*sqrt(2))/147", "decimal": format(2-lam, ".12f")
            },
            "retained_space_exponent_in_n": rational_record(Fraction(5, 3)),
            "CPM_general_query_exponent_at_same_preprocessing_limit": {
                "exact": "(10+48*sqrt(2))/147", "decimal": format(2*lam, ".12f")
            },
        },
    }


def main():
    q = Fraction(437, 1000)
    gamma = Fraction(63, 1000)
    macro = Fraction(1, 2)  # B and H are both on the order of D^macro.
    assert q + gamma == macro
    saving = macro / q
    assert saving == Fraction(500, 437)

    # n / D^q >= D^18 and B^2 <= (n / B)^.172 at the thin endpoint.
    dimension_endpoint = 1 / (18 + q)
    query_endpoint = dimension_endpoint * q
    classical_alpha = Fraction(172, 1000)
    assert query_endpoint == Fraction(437, 18437)
    assert dimension_endpoint < classical_alpha * (1 - macro * dimension_endpoint)

    # Without micro-queries use B=x and solve x^2 <= (n/x)^.172.
    macro_endpoint = classical_alpha / (2 + classical_alpha)
    assert macro_endpoint == Fraction(43, 543)

    x_exp = Fraction(1, 50)
    assert x_exp < query_endpoint
    example = {
        "query_exponent_in_n": x_exp,
        "new_preprocessing_exponent_in_n": 2 - saving * x_exp,
        "CPM_constant_alphabet_preprocessing_exponent_in_n": 2 - x_exp,
        "CPM_general_alphabet_preprocessing_exponent_in_n": 2 - x_exp / 2,
    }
    figures = {
        "AF_F14_outer_saving_in_D": macro,
        "AF_F14_query_exponent_in_D": q,
        "AF_F14_saving_in_x": saving,
        "AF_F14_maximum_query_exponent_in_n": query_endpoint,
        "Coppersmith_maximum_macro_only_query_exponent_in_n": macro_endpoint,
    }
    result = {
        "concrete_bounds": {key: rational_record(value) for key, value in figures.items()},
        "example_x_equals_n_to_one_fiftieth": {
            key: rational_record(value) for key, value in example.items()
        },
        "A04_macro_only": a04_bounds(),
        "AF_F16_example_K_equals_2": general_tradeoff_example(),
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    with localcontext() as context:
        context.prec = 70
        main()
