#!/usr/bin/env python3
"""Reproducible finite checks for Sparse observations on noisy trees.

All Bayes and quantile-discrepancy checks use fractions.Fraction. Capacity
optimization checks use floating point and exhaustive subset comparison;
they are consistency checks, not formal verification of the theorems.
Standard library only. Run: python3 code/verify.py --output verification.json
"""
from __future__ import annotations

import argparse
from fractions import Fraction as F
from itertools import combinations, product
import json
import math
from pathlib import Path
import random

if not __debug__:
    raise RuntimeError("Run without -O: this verification program uses assertions.")


def inverse_sqrt_interval(q, bits=80):
    """Guaranteed rational bounds for q**(-1/2), q>0."""
    q = F(q)
    assert q > 0
    scale = 1 << bits
    floor = math.isqrt((q.numerator * scale * scale) // q.denominator)
    assert floor > 0
    lo, hi = F(floor, scale), F(floor + 1, scale)
    assert lo * lo <= q <= hi * hi
    return 1 / hi, 1 / lo


class Tree:
    def __init__(self, parents, channels):
        assert len(parents) == len(channels) and parents[0] == -1
        self.parents = parents
        self.channels = [F(x) for x in channels]
        self.children = [[] for _ in parents]
        for v in range(1, len(parents)):
            assert 0 <= parents[v] < v and 0 < self.channels[v] <= 1
            self.children[parents[v]].append(v)
        self.leaves = []
        def visit(v):
            if not self.children[v]:
                self.leaves.append(v)
            for w in self.children[v]:
                visit(w)
        visit(0)
        self.R = [F(1)] * len(parents)
        self.a = [F(0)] * len(parents)
        for v in range(1, len(parents)):
            self.R[v] = self.R[parents[v]] * self.channels[v] ** 2
            self.a[v] = self.R[v] ** -2 - self.R[parents[v]] ** -2
        self.below = [set() for _ in parents]
        for v in reversed(range(len(parents))):
            if not self.children[v]:
                self.below[v] = {v}
            else:
                self.below[v] = set().union(*(self.below[w] for w in self.children[v]))

    def path(self, v):
        p = []
        while v:
            p.append(v)
            v = self.parents[v]
        return p[::-1]

    def capacity(self, selected):
        selected = set(selected)
        cap = [0.0] * len(self.parents)
        for v in reversed(range(len(cap))):
            if not self.children[v]:
                cap[v] = math.inf if v in selected else 0.0
            else:
                total = 0.0
                for w in self.children[v]:
                    if cap[w] == 0:
                        continue
                    denominator = float(self.a[w]) + (0.0 if math.isinf(cap[w]) else cap[w] ** -2)
                    total += math.inf if denominator == 0 else denominator ** -0.5
                cap[v] = total
        return cap[0]

    def optimal_flow(self):
        """Floating point full-boundary minimizer; only used illustratively."""
        energy = [0.0] * len(self.parents)
        split = {}
        for v in reversed(range(len(energy))):
            if not self.children[v]:
                continue
            den = [float(self.a[w]) + energy[w] for w in self.children[v]]
            zero = next((i for i, d in enumerate(den) if d == 0), None)
            if zero is not None:
                split[v] = [float(i == zero) for i in range(len(den))]
                energy[v] = 0.0
            else:
                b = [d ** -0.5 for d in den]
                total = sum(b)
                split[v] = [x / total for x in b]
                energy[v] = total ** -2
        mass = [0.0] * len(energy)
        mass[0] = 1.0
        for v in range(len(mass)):
            for w, proportion in zip(self.children[v], split.get(v, [])):
                mass[w] = mass[v] * proportion
        return {v: mass[v] for v in self.leaves}

    def greedy(self):
        selected = set()
        result = []
        for _ in self.leaves:
            candidates = [(self.capacity(selected | {v}), -v, v)
                          for v in self.leaves if v not in selected]
            value, _, chosen = max(candidates)
            selected.add(chosen)
            result.append((tuple(sorted(selected)), value))
        return result

    def capacity_interval(self, selected, bits=80):
        """Exact rational enclosure, for strictly positive edge weights."""
        selected = set(selected)
        cap = [(F(0), F(0)) for _ in self.parents]
        for v in reversed(range(len(cap))):
            if not self.children[v]:
                cap[v] = None if v in selected else (F(0), F(0))
                continue
            lower, upper = F(0), F(0)
            for w in self.children[v]:
                assert self.a[w] > 0
                child = cap[w]
                if child is None:
                    lo, hi = inverse_sqrt_interval(self.a[w], bits)
                elif child[1] == 0:
                    lo, hi = F(0), F(0)
                else:
                    assert child[0] > 0
                    lo = inverse_sqrt_interval(self.a[w] + child[0] ** -2, bits)[0]
                    hi = inverse_sqrt_interval(self.a[w] + child[1] ** -2, bits)[1]
                lower += lo
                upper += hi
            cap[v] = (lower, upper)
        return cap[0]

    def information(self, selected):
        """Exact normalized chi-square information, in [0,1]."""
        selected = tuple(sorted(selected))
        if not selected:
            return F(0)
        total = F(0)
        for assignment in product(range(4), repeat=len(selected)):
            observed = dict(zip(selected, assignment))
            likelihood = [None] * len(self.parents)
            for v in reversed(range(len(likelihood))):
                if v in observed:
                    likelihood[v] = [F(i == observed[v]) for i in range(4)]
                elif not self.children[v]:
                    likelihood[v] = [F(1)] * 4
                else:
                    values = [F(1)] * 4
                    for w in self.children[v]:
                        lam = self.channels[w]
                        common = (1 - lam) * sum(likelihood[w]) / 4
                        for i in range(4):
                            values[i] *= lam * likelihood[w][i] + common
                    likelihood[v] = values
            ell = likelihood[0]
            z = sum(ell)
            if z:
                total += (4 * sum(x*x for x in ell) - z*z) / (12*z)
        return total


def subsets(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def midpoint_quantiles(leaves, mass, k):
    """Exact when masses are Fraction; zero-mass intervals are skipped."""
    result = {v: F(0) for v in leaves}
    i, right = 0, mass[leaves[0]]
    for j in range(k):
        point = F(2*j + 1, 2*k)
        while point >= right and i + 1 < len(leaves):
            i += 1
            right += mass[leaves[i]]
        result[leaves[i]] += F(1, k)
    return result


def energy(tree, masses):
    flow = {v: sum((masses[b] for b in tree.below[v]), F(0))
            for v in range(1, len(tree.parents))}
    value = max(sum((tree.a[v] * flow[v]**2 for v in tree.path(b)), F(0))
                for b in tree.leaves)
    return value, flow


def random_tree(rng, leaf_count):
    parents, channels = [-1], [F(1)]
    available = [0]
    choices = [F(1, 3), F(1, 2), F(2, 3), F(3, 4), F(4, 5)]
    for _ in range(leaf_count - 1):
        v = rng.choice(available)
        available.remove(v)
        for _ in range(2):
            available.append(len(parents))
            parents.append(v)
            channels.append(rng.choice(choices))
    return Tree(parents, channels)


def run():
    rng = random.Random(20261130)
    random_cases = 160
    budgets_checked = 0
    quantile_checks = 0
    worst_greedy_error = 0.0
    for index in range(random_cases):
        tree = random_tree(rng, rng.randint(2, 8))
        best = [0.0] * (len(tree.leaves) + 1)
        for s in subsets(tree.leaves):
            best[len(s)] = max(best[len(s)], tree.capacity(s))
        for k, (_, value) in enumerate(tree.greedy(), 1):
            err = abs(value - best[k]) / max(1.0, best[k])
            worst_greedy_error = max(worst_greedy_error, err)
            assert err < 1e-11, (index, k, value, best[k])
            budgets_checked += 1
        diffs = [best[k] - best[k-1] for k in range(1, len(best))]
        assert all(diffs[j] <= diffs[j-1] + 1e-10 for j in range(1, len(diffs)))

        numerators = [rng.randint(0, 25) for _ in tree.leaves]
        if not any(numerators):
            numerators[0] = 1
        mass = {v: F(x, sum(numerators)) for v, x in zip(tree.leaves, numerators)}
        e, f = energy(tree, mass)
        d2 = max(sum((tree.a[v] for v in tree.path(b)), F(0)) for b in tree.leaves)
        for k in range(1, 13):
            rounded = midpoint_quantiles(tree.leaves, mass, k)
            e2, f2 = energy(tree, rounded)
            assert sum(rounded.values()) == 1
            assert sum(x > 0 for x in rounded.values()) <= k
            for v in f:
                assert abs(f2[v] - f[v]) <= F(1, k)
            # Square an inequality only after establishing its LHS positive.
            delta = e2 - e - d2 / k**2
            if delta > 0:
                assert delta**2 <= 4 * e * d2 / k**2
            quantile_checks += 1

    cases = {
        "balanced_binary_half": Tree([-1, 0, 0, 1, 1, 2, 2], [1]+[F(1,2)]*6),
        "balanced_binary_three_quarters": Tree([-1, 0, 0, 1, 1, 2, 2], [1]+[F(3,4)]*6),
        "unequal_depth_equal_attenuation": Tree([-1, 0, 0, 2, 2], [1,F(1,4),F(1,2),F(1,2),F(1,2)]),
        "star_half": Tree([-1, 0, 0, 0, 0, 0], [1]+[F(1,2)]*5),
        "heterogeneous": Tree([-1, 0, 0, 1, 1, 2, 2], [1,F(1,3),F(3,4),F(1,2),F(2,3),F(4,5),F(1,2)]),
    }
    exact_results = []
    posterior_subset_checks = 0
    for name, tree in cases.items():
        infos = {}
        for s in subsets(tree.leaves):
            info = tree.information(s)
            infos[s] = info
            assert 0 <= info <= 1
            assert info <= sum((tree.R[v] for v in s), F(0))
            posterior_subset_checks += 1
            if len(s) == 1:
                assert info == tree.R[s[0]]
        full = infos[tuple(sorted(tree.leaves))]
        equal = len({tree.R[v] for v in tree.leaves}) == 1
        attenuation = tree.R[tree.leaves[0]] if equal else None
        rows = []
        for k, (greedy_set, greedy_cap) in enumerate(tree.greedy(), 1):
            optimum = max(v for s, v in infos.items() if len(s) <= k)
            greedy_info = infos[greedy_set]
            row = {"k": k, "optimal_information": str(optimum),
                   "optimal_information_decimal": float(optimum),
                   "capacity_greedy_information": str(greedy_info),
                   "capacity_greedy_set": list(greedy_set),
                   "greedy_capacity": greedy_cap}
            if equal:
                target = min(full, k*attenuation)
                assert optimum <= target
                assert greedy_info >= F(1, 1000000)*target
                row["theoretical_budget_scale"] = float(target)
                row["greedy_information_over_scale"] = float(greedy_info/target)
            rows.append(row)
        exact_results.append({"name": name, "leaf_count": len(tree.leaves),
                              "common_attenuation": str(attenuation) if equal else None,
                              "full_information": str(full), "rows": rows})
    kappa = F(2,3000)/(1+F(9,3000))**3
    assert kappa > F(1,1600)
    assert F(1858) < 44**2
    # An explicit guard against conflating capacity optimization with exact
    # Bayesian-information optimization. All channels are exact rationals.
    counter = Tree([-1, 0, 0, 1, 1, 2, 2],
                   [1,F(867,1000),F(136,1000),F(830,1000),
                    F(150,1000),F(492,1000),F(736,1000)])
    cap_set = (3,4)
    other_set = (3,6)
    i_cap, i_other = counter.information(cap_set), counter.information(other_set)
    assert i_cap < i_other
    assert counter.capacity(cap_set) > counter.capacity(other_set)
    assert counter.greedy()[1][0] == cap_set
    pair_bounds = {pair: counter.capacity_interval(pair)
                   for pair in combinations(counter.leaves, 2)}
    assert all(pair_bounds[cap_set][0] > bounds[1]
               for pair, bounds in pair_bounds.items() if pair != cap_set)
    counterexample = {
        "parents": counter.parents,
        "channels": [str(x) for x in counter.channels],
        "capacity_optimal_pair": list(cap_set),
        "better_information_pair": list(other_set),
        "capacity_of_capacity_pair": counter.capacity(cap_set),
        "capacity_of_information_pair": counter.capacity(other_set),
        "information_of_capacity_pair": str(i_cap),
        "information_of_information_pair": str(i_other),
        "information_of_capacity_pair_decimal": float(i_cap),
        "information_of_information_pair_decimal": float(i_other),
        "capacity_optimality_certification": "Exact rational interval separation for all six pairs.",
        "capacity_pair_intervals": [
            {"pair": list(pair), "lower": str(bounds[0]), "upper": str(bounds[1])}
            for pair, bounds in pair_bounds.items()
        ],
    }
    return {
        "status": "PASS",
        "scope": "Finite exact-rational and floating-point consistency checks, not proof-assistant verification; no source theorem or infinite asymptotic verified computationally.",
        "seed": 20261130,
        "random_trees": random_cases,
        "greedy_budgets_against_exhaustive_search": budgets_checked,
        "maximum_relative_greedy_capacity_error": worst_greedy_error,
        "exact_quantile_and_energy_checks": quantile_checks,
        "exact_posterior_subset_checks": posterior_subset_checks,
        "kappa": str(kappa),
        "posterior_examples": exact_results,
        "capacity_is_not_information_counterexample": counterexample,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", default="verification.json")
    args = parser.parse_args()
    report = run()
    output = Path(args.output)
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, indent=2) + "\n")
    summary = {k: v for k, v in report.items()
               if k not in ("posterior_examples", "capacity_is_not_information_counterexample")}
    print(json.dumps(summary, indent=2))
