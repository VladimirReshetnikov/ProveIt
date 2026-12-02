"""Check the cyclic certificate and its continuous torus lift, using exact arithmetic."""

import json
from fractions import Fraction
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    path = Path(__file__).with_name("certificate.json")
    data = json.loads(path.read_text(encoding="utf-8"))
    p = data["modulus"]
    max_j = data["max_exponent"]
    raw_residues = data["residues"]
    residues = set(raw_residues)
    witnesses = data["witness_exponent_by_center"]
    require((p, max_j) == (61, 13), "Unexpected certificate parameters")
    require(len(raw_residues) == len(residues) == 30, "Expected 30 distinct residues")
    require(all(isinstance(x, int) and 0 <= x < p for x in residues), "Residue out of range")
    require(len(witnesses) == p, "Missing center")

    # j indexes the smaller integer step. The clock runs in decreasing order.
    for x, j in enumerate(witnesses):
        require(isinstance(j, int) and 0 <= j <= max_j, f"Invalid index for {x}")
        offsets = (-(2 ** (j + 1)), -(2**j), 2**j, 2 ** (j + 1))
        require(all((x + step) % p in residues for step in offsets), f"Failed center {x}")

    runs = sum((x - 1) % p not in residues for x in residues)
    radius = Fraction(51, 100)  # in units of 1/p
    require(Fraction(1, 2) < radius < 1, "Unsupported overlap pattern")
    hole_measure = (len(residues) + runs * (2 * radius - 1)) / p
    require(runs == 13 and hole_measure == Fraction(1513, 3050), "Wrong circle measure")
    require(hole_measure < Fraction(1, 2), "Hole set too large")

    base = Fraction(1, 2)
    tol = Fraction(1, 10**7)
    multiplier = 2 ** (max_j + 2)
    max_error = Fraction(0)
    for j in witnesses:
        n = max_j + 1 - j
        for k, grid_step in ((n, 2 ** (j + 1)), (n + 1, 2**j)):
            require(multiplier * base**k == grid_step, "Cyclic-to-real index mismatch")
            # Positive coefficient magnitudes vary in [1-tol,1+tol].
            # Both endpoints are positive, so the product is monotone in both variables.
            lower = multiplier * (1 - tol) * (base - tol) ** k
            upper = multiplier * (1 + tol) * (base + tol) ** k
            max_error = max(max_error, grid_step - lower, upper - grid_step)
    require(Fraction(1, 2) + max_error < radius, "Insufficient open-arc margin")

    print(f"Verified all {p} residue centers, with four simultaneous hits each.")
    print(f"{len(residues)} residues in {runs} circular runs; hole measure = {hole_measure}.")
    print("The full parameter rectangle gives two consecutive generations (1 <= n <= 14).")
    print(f"Maximum perturbation in grid units = {max_error}.")
    print(f"Remaining margin in grid units = {radius - Fraction(1, 2) - max_error}.")


if __name__ == "__main__":
    main()
