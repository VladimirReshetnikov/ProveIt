"""Compare the lattice scan with direct budget enumeration on three families."""
from copy import deepcopy
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt, lcm
from pathlib import Path
import json
from short_height import decide

HERE = Path(__file__).resolve().parent


def direct_cost(point, gauges):
    # Denominators give every denominator valuation simultaneously at ordinary
    # primes. Replace the valuations at all exceptional primes by their true costs.
    cost = lcm(*(x.denominator for x in point))
    for p, A in gauges.items():
        while cost % p == 0:
            cost //= p
        ys = [sum(c*x for c, x in zip(row, point)) for row in A]
        d = lcm(*(y.denominator for y in ys))
        while d % p == 0:
            cost *= p
            d //= p
    return cost


def check_family(data, denom_at_zero_cost, budgets, caps, plucker=False):
    G = [[F(x) for x in row] for row in data["gram"]]
    gauges = {int(p): [[F(a) for a in row] for row in A]
              for p, A in data.get("gauges", {}).items()}
    n = len(G)
    # A Gershgorin lower bound independent of the inverse-Gram radii.
    eigen_lower = min(row[i] - sum(abs(a) for j, a in enumerate(row) if i != j)
                      for i, row in enumerate(G))
    assert eigen_lower > 0
    costs_heights = set()
    for den in range(1, 1 + denom_at_zero_cost * int(max(budgets))):
        bound = max(caps) * den**2 / eigen_lower
        rad = isqrt(bound.numerator // bound.denominator)
        for z in product(range(-rad, rad+1), repeat=n):
            if not any(z) or gcd(den, *z) != 1:
                continue
            if plucker and (z[0]*z[5] - z[1]*z[4] + z[2]*z[3]):
                continue
            height = sum(G[i][j]*z[i]*z[j] for i in range(n) for j in range(n)) / den**2
            if height >= max(caps):
                continue
            point = [F(a, den) for a in z]
            cost = direct_cost(point, gauges)
            if cost <= max(budgets):
                costs_heights.add((cost, height))
    total = 0
    for W, T in product(budgets, caps):
        d = dict(data, budget=str(W), threshold=str(T))
        answer = decide(d)
        expected = any(cost <= W and height < T for cost, height in costs_heights)
        assert answer["strictly_below"] == expected, (d, answer, expected)
        if expected:
            x = list(map(F, answer["witness"]))
            q = sum(G[i][j]*x[i]*x[j] for i in range(n) for j in range(n))
            assert direct_cost(x, gauges) <= W and q == F(answer["squared_norm"]) < T
            if plucker:
                assert x[0]*x[5]-x[1]*x[4]+x[2]*x[3] == 0
        total += 1
    return total


def main():
    small = json.loads((HERE / "two_dimensional.json").read_text())
    # The zero-cost lattice in this example lies in (1/2) Z^2.
    total = check_family(small, 2, [F(1), F(2), F(5,2), F(3)],
                         [F(1,18), F(1,8), F(9,64), F(1,2), F(3,4)])
    assert decide(small)["squared_norm"] == "1/8"
    assert not decide(dict(small, threshold="1/8"))["strictly_below"]
    # The inverse of the marked 3-gauge has only denominators dividing 3.
    mixed = deepcopy(small)
    mixed["gauges"]["3"] = [[1, "1/3"], [0, 1]]
    total += check_family(mixed, 6, [F(1), F(2), F(3)], [F(1,18), F(1,8), F(1,2), F(3,4)])
    wedge = json.loads((HERE / "plucker.json").read_text())
    for constrained in [True, False]:
        example = wedge if constrained else dict(wedge, equations=[])
        total += check_family(example, 1, [F(1)], [F(1), F(11,10), F(2), F(21,10)], constrained)
    assert decide(wedge)["strictly_below"] is False
    assert decide(dict(wedge, equations=[]))["strictly_below"] is True
    for bad in (dict(small, gram=[[0,0],[0,1]]), dict(small, gram=[[1,1],[0,1]]),
                dict(small, gauges={"2":[[1,1],[1,1]]}),
                dict(small, equations=[[[1,[1,0]], [1,[0,0]]]])):
        try:
            decide(bad)
        except ValueError:
            continue
        raise AssertionError("invalid matrix or cone accepted")
    print(f"{total} exact strict-cap decisions matched direct rational enumeration")
    print("The nonintegral witness (-1/4,1/4) has squared norm 1/8 and cost 2.")
    print("The Plucker test excludes a low vector accepted by the ambient six-dimensional scan.")


if __name__ == "__main__":
    main()
