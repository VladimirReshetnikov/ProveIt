#!/usr/bin/env python3
"""Exact finite checks for rank-changing PSD coordinate regularization.

This is a reference implementation using dense rational Gaussian elimination.
It DOES NOT implement the fast dynamic inverse backend or demonstrate the
paper's asymptotic running time. No third-party package is required.
"""
from __future__ import annotations

import itertools
import json
import random
from fractions import Fraction as F
from pathlib import Path


def matrix(rows):
    return [[F(x) for x in row] for row in rows]


def zeros(n, m=None):
    return [[F(0) for _ in range(n if m is None else m)] for _ in range(n)]


def eye(n):
    return [[F(i == j) for j in range(n)] for i in range(n)]


def transpose(a):
    return [list(row) for row in zip(*a)] if a else []


def add(a, b):
    return [[x + y for x, y in zip(ar, br)] for ar, br in zip(a, b)]


def sub(a, b):
    return [[x - y for x, y in zip(ar, br)] for ar, br in zip(a, b)]


def mul(a, b):
    if not a:
        return []
    bt = transpose(b)
    return [[sum((x * y for x, y in zip(ar, bc)), F(0)) for bc in bt] for ar in a]


def outer(u, delta=F(1)):
    return [[delta * x * y for y in u] for x in u]


def submatrix(a, rows, cols):
    return [[a[i][j] for j in cols] for i in rows]


def determinant(a):
    n = len(a)
    if n == 0:
        return F(1)
    a = [row[:] for row in a]
    value = F(1)
    for j in range(n):
        k = next((k for k in range(j, n) if a[k][j]), None)
        if k is None:
            return F(0)
        if j != k:
            a[j], a[k] = a[k], a[j]
            value = -value
        pivot = a[j][j]
        value *= pivot
        for i in range(j + 1, n):
            scale = a[i][j] / pivot
            for k in range(j + 1, n):
                a[i][k] -= scale * a[j][k]
            a[i][j] = F(0)
    return value


def inverse(a):
    n = len(a)
    if not n:
        return []
    a = [row[:] + erow for row, erow in zip(a, eye(n))]
    for j in range(n):
        k = next((k for k in range(j, n) if a[k][j]), None)
        if k is None:
            raise ArithmeticError("singular matrix supplied to reference inverse")
        a[j], a[k] = a[k], a[j]
        pivot = a[j][j]
        a[j] = [x / pivot for x in a[j]]
        for i in range(n):
            if i == j:
                continue
            scale = a[i][j]
            a[i] = [x - scale * y for x, y in zip(a[i], a[j])]
    return [row[n:] for row in a]


def rank(a):
    if not a:
        return 0
    a = [row[:] for row in a]
    r = 0
    for j in range(len(a[0])):
        k = next((k for k in range(r, len(a)) if a[k][j]), None)
        if k is None:
            continue
        a[r], a[k] = a[k], a[r]
        pivot = a[r][j]
        a[r] = [x / pivot for x in a[r]]
        for i in range(r + 1, len(a)):
            scale = a[i][j]
            a[i] = [x - scale * y for x, y in zip(a[i], a[r])]
        r += 1
        if r == len(a):
            break
    return r


def positive_definite(a):
    if a != transpose(a):
        return False
    return all(determinant([row[:k] for row in a[:k]]) > 0 for k in range(1, len(a) + 1))


def positive_semidefinite(a):
    if a != transpose(a):
        return False
    a = [row[:] for row in a]
    while a:
        if any(a[i][i] < 0 for i in range(len(a))):
            return False
        p = next((i for i in range(len(a)) if a[i][i] > 0), None)
        if p is None:
            return all(x == 0 for row in a for x in row)
        indices = [i for i in range(len(a)) if i != p]
        a = [[a[i][j] - a[i][p] * a[p][j] / a[p][p] for j in indices] for i in indices]
    return True


def characteristic_shift_coefficients(a):
    """Independent Leibniz expansion of det(t I + A), ascending powers."""
    n = len(a)
    out = [F(0)] * (n + 1)
    for permutation in itertools.permutations(range(n)):
        inversions = sum(permutation[i] > permutation[j] for i in range(n) for j in range(i + 1, n))
        p = [F(-1 if inversions % 2 else 1)]
        for i, j in enumerate(permutation):
            q = [a[i][j], F(i == j)]
            nxt = [F(0)] * (len(p) + 1)
            for k, x in enumerate(p):
                nxt[k] += x * q[0]
                nxt[k + 1] += x * q[1]
            p = nxt
        out = [x + y for x, y in zip(out, p)]
    return out


def regularized(a, anchors):
    m = [row[:] for row in a]
    for b in anchors:
        m[b][b] += 1
    return m


def choose_anchors(a):
    n = len(a)
    r = rank(a)
    for principal in itertools.combinations(range(n), r):
        if determinant(submatrix(a, principal, principal)) > 0:
            return [i for i in range(n) if i not in principal]
    raise AssertionError("PSD matrix has no maximal positive principal minor")


def three_block(m):
    n = len(m)
    t = zeros(3 * n)
    for block in range(3):
        for i in range(n):
            for j in range(n):
                t[block * n + i][block * n + j] = m[i][j]
        if block < 2:
            for i in range(n):
                t[block * n + i][(block + 1) * n + i] = 1
    return t


class ReferenceStructure:
    def __init__(self, a, name):
        self.name = name
        self.a = matrix(a)
        assert positive_semidefinite(self.a)
        self.n = len(a)
        self.anchors = choose_anchors(self.a)
        self.m = regularized(self.a, self.anchors)
        self.det_m = determinant(self.m)
        self.copies = [[row[:] for row in self.m] for _ in range(3)]
        self.events = []
        self.entry_updates = 0
        self.replicated_entry_updates = 0
        self.nonsymmetric_intermediates = 0
        self.checks = 0
        self.cache_checks = 0
        self.woodbury_updates = 0
        self.anchor_borderings = 0
        self.anchor_deletions = 0
        g = inverse(self.m)
        self.h = submatrix(mul(g, g), self.anchors, self.anchors)
        self.j = submatrix(mul(mul(g, g), g), self.anchors, self.anchors)
        self.h_inv = inverse(self.h)
        self.det_h = determinant(self.h)
        self.trace_g = sum(g[i][i] for i in range(self.n))
        self.verify()

    def entry_change(self, i, j, value):
        if not value:
            return
        g = inverse(self.m)
        multiplier = 1 + value * g[j][i]
        assert multiplier != 0
        self.det_m *= multiplier
        self.m[i][j] += value
        assert determinant(self.m) == self.det_m
        sym = [[(self.m[i][j] + self.m[j][i]) / 2 for j in range(self.n)] for i in range(self.n)]
        assert positive_definite(sym), "buffer did not preserve positive symmetric part"
        if self.m != transpose(self.m):
            self.nonsymmetric_intermediates += 1
        for block in range(3):
            self.copies[block][i][j] += value
            assert all(determinant(copy) != 0 for copy in self.copies)
            self.replicated_entry_updates += 1
        assert all(copy == self.m for copy in self.copies)
        self.entry_updates += 1

    def safe_sparse_change(self, f):
        final = add(self.m, f)
        assert positive_definite(self.m) and positive_definite(final)
        support = sorted({i for i in range(self.n) for j in range(self.n) if f[i][j]} |
                         {j for i in range(self.n) for j in range(self.n) if f[i][j]})
        buffer = 1 + sum((abs(x) for row in f for x in row), F(0))
        for i in support:
            self.entry_change(i, i, buffer)
        for i in support:
            for j in support:
                self.entry_change(i, j, f[i][j])
        for i in support:
            self.entry_change(i, i, -buffer)
        assert self.m == final

    def verify_cache(self):
        """Also valid when anchors temporarily contain a redundant coordinate."""
        g = inverse(self.m)
        g2, g3 = mul(g, g), mul(mul(g, g), g)
        assert self.h == submatrix(g2, self.anchors, self.anchors)
        assert self.j == submatrix(g3, self.anchors, self.anchors)
        assert self.h_inv == inverse(self.h)
        assert self.det_h == determinant(self.h)
        assert self.trace_g == sum(g[i][i] for i in range(self.n))
        self.cache_checks += 1

    def symmetric_rank_one(self, u, delta):
        """Update H,J,H^-1,det(H) with a rank-two Woodbury calculation.

        Dense inversion here stands in for the constant-by-|B| inverse-strip
        oracle of the fast theorem. Caches update only at symmetric endpoints,
        never at nonsymmetric buffered intermediate matrices.
        """
        u, delta = [F(x) for x in u], F(delta)
        g = inverse(self.m)
        g2, g3 = mul(g, g), mul(mul(g, g), g)
        gu = [sum((g[i][j] * u[j] for j in range(self.n)), F(0)) for i in range(self.n)]
        g2u = [sum((g2[i][j] * u[j] for j in range(self.n)), F(0)) for i in range(self.n)]
        g3u = [sum((g3[i][j] * u[j] for j in range(self.n)), F(0)) for i in range(self.n)]
        base = sum((u[i] * gu[i] for i in range(self.n)), F(0))
        denominator = 1 + delta * base
        assert denominator > 0
        t = -delta / denominator
        x = [gu[b] for b in self.anchors]
        y = [g2u[b] for b in self.anchors]
        z = [g3u[b] for b in self.anchors]
        s = sum((u[i] * g2u[i] for i in range(self.n)), F(0))
        q = sum((u[i] * g3u[i] for i in range(self.n)), F(0))
        k = len(self.anchors)
        h_new = [[self.h[i][j] + t * (y[i] * x[j] + x[i] * y[j]) + t*t*s*x[i]*x[j]
                  for j in range(k)] for i in range(k)]
        j_new = [[self.j[i][j]
                  + t * (z[i]*x[j] + y[i]*y[j] + x[i]*z[j])
                  + t*t * (s * (y[i]*x[j] + x[i]*y[j]) + q*x[i]*x[j])
                  + t*t*t*s*s*x[i]*x[j]
                  for j in range(k)] for i in range(k)]
        if k:
            u_small = [[x[i], y[i]] for i in range(k)]
            coeff = [[t*t*s, t], [t, F(0)]]
            ru = mul(self.h_inv, u_small)
            small = add(eye(2), mul(coeff, mul(transpose(u_small), ru)))
            correction = mul(mul(mul(ru, inverse(small)), coeff), transpose(ru))
            r_new = sub(self.h_inv, correction)
            det_new = self.det_h * determinant(small)
        else:
            r_new, det_new = [], F(1)
        self.trace_g += t * s
        f = outer(u, delta)
        support = [i for i in range(self.n) if u[i]]
        if len(support) == 1:
            i = support[0]
            assert positive_definite(add(self.m, f))
            self.entry_change(i, i, f[i][i])
        else:
            self.safe_sparse_change(f)
        self.h, self.j, self.h_inv, self.det_h = h_new, j_new, r_new, det_new
        self.woodbury_updates += 1
        self.verify_cache()

    def insert_anchor(self, new_anchor):
        assert new_anchor not in self.anchors
        g = inverse(self.m)
        g2, g3 = mul(g, g), mul(mul(g, g), g)
        k = len(self.anchors)
        v = [g2[b][new_anchor] for b in self.anchors]
        w = [sum((self.h_inv[i][j] * v[j] for j in range(k)), F(0)) for i in range(k)]
        schur = g2[new_anchor][new_anchor] - sum((v[i] * w[i] for i in range(k)), F(0))
        assert schur > 0
        h = [self.h[i][:] + [v[i]] for i in range(k)] + [v[:] + [g2[new_anchor][new_anchor]]]
        j = [self.j[i][:] + [g3[b][new_anchor]] for i, b in enumerate(self.anchors)]
        j += [[g3[new_anchor][b] for b in self.anchors] + [g3[new_anchor][new_anchor]]]
        r = [[self.h_inv[i][j] + w[i]*w[j]/schur for j in range(k)] + [-w[i]/schur]
             for i in range(k)]
        r += [[-x/schur for x in w] + [1/schur]]
        old_order = self.anchors + [new_anchor]
        self.anchors = sorted(old_order)
        permutation = [old_order.index(b) for b in self.anchors]
        self.h = submatrix(h, permutation, permutation)
        self.j = submatrix(j, permutation, permutation)
        self.h_inv = submatrix(r, permutation, permutation)
        self.det_h *= schur
        self.anchor_borderings += 1
        self.verify_cache()

    def delete_anchor(self, old_anchor):
        index = self.anchors.index(old_anchor)
        keep = [i for i in range(len(self.anchors)) if i != index]
        diagonal = self.h_inv[index][index]
        assert diagonal > 0
        r = [[self.h_inv[i][j] - self.h_inv[i][index]*self.h_inv[index][j]/diagonal
              for j in keep] for i in keep]
        self.h = submatrix(self.h, keep, keep)
        self.j = submatrix(self.j, keep, keep)
        self.h_inv = r
        self.det_h *= diagonal
        self.anchors.remove(old_anchor)
        self.anchor_deletions += 1
        self.verify_cache()

    def update(self, u, delta):
        u = [F(x) for x in u]
        delta = F(delta)
        target = add(self.a, outer(u, delta))
        assert positive_semidefinite(target), "test update violates the PSD promise"
        if not delta or not any(u):
            self.a = target
            self.events.append({"kind": "no_op"})
            self.verify()
            return
        g = inverse(self.m)
        z = [sum((g[i][j] * u[j] for j in range(self.n)), F(0)) for i in range(self.n)]
        q = sum((u[i] * z[i] for i in range(self.n)), F(0))
        assert q > 0
        denom = 1 + delta * q
        support = [i for i in range(self.n) if u[i]]
        old_anchors = self.anchors[:]
        event = {"delta": str(delta), "support": support, "anchors_before": old_anchors,
                 "woodbury_denominator_before_repair": str(denom)}
        if delta > 0:
            changing = next((b for b in self.anchors if z[b]), None)
            self.symmetric_rank_one(u, delta)
            if changing is None:
                event["kind"] = "positive_rank_preserving"
            else:
                assert 1 - inverse(self.m)[changing][changing] > 0
                coordinate = [F(i == changing) for i in range(self.n)]
                self.symmetric_rank_one(coordinate, F(-1))
                self.delete_anchor(changing)
                event.update(kind="rank_increase", removed_anchor=changing,
                             anchor_outside_update_support=changing not in support)
        else:
            assert all(z[b] == 0 for b in self.anchors)
            assert denom >= 0
            if denom > 0:
                self.symmetric_rank_one(u, delta)
                event["kind"] = "negative_rank_preserving"
            else:
                added = next(i for i in support if z[i])
                assert added not in self.anchors
                coordinate = [F(i == added) for i in range(self.n)]
                self.symmetric_rank_one(coordinate, F(1))
                self.insert_anchor(added)
                self.symmetric_rank_one(u, delta)
                event.update(kind="rank_decrease", added_anchor=added)
        self.a = target
        event["anchors_after"] = self.anchors[:]
        self.events.append(event)
        self.verify()

    def verify(self):
        n, b = self.n, self.anchors
        self.verify_cache()
        assert self.m == regularized(self.a, b)
        assert positive_definite(self.m)
        nullity = n - rank(self.a)
        assert len(b) == nullity
        g = inverse(self.m)
        assert submatrix(g, b, b) == eye(len(b))
        g2, g3 = mul(g, g), mul(mul(g, g), g)
        actual_inverse = inverse(three_block(self.m))
        indices = list(range(n))
        assert submatrix(actual_inverse, indices, indices) == g
        assert submatrix(actual_inverse, indices, [n + i for i in indices]) == [[-x for x in row] for row in g2]
        assert submatrix(actual_inverse, indices, [2 * n + i for i in indices]) == g3
        if b:
            h, j = submatrix(g2, b, b), submatrix(g3, b, b)
            r = inverse(h)
            c = mul(mul(r, j), r)
            ab, bb = submatrix(g, indices, b), submatrix(g2, indices, b)
            p = mul(mul(ab, r), transpose(ab))
            ap = add(sub(sub(g, mul(mul(ab, r), transpose(bb))),
                         mul(mul(bb, r), transpose(ab))),
                     mul(mul(ab, c), transpose(ab)))
            pseudodet = self.det_m * determinant(h)
        else:
            p, ap, pseudodet = zeros(n), g, self.det_m
        # Independent defining identities, not a second copy of the entry formula.
        assert mul(mul(self.a, ap), self.a) == self.a
        assert mul(mul(ap, self.a), ap) == ap
        assert mul(self.a, ap) == transpose(mul(self.a, ap))
        assert mul(ap, self.a) == transpose(mul(ap, self.a))
        assert p == transpose(p) and mul(p, p) == p
        assert mul(self.a, p) == zeros(n)
        assert sum(p[i][i] for i in range(n)) == nullity
        assert mul(self.a, ap) == sub(eye(n), p)
        cp = characteristic_shift_coefficients(self.a)
        assert all(cp[k] == 0 for k in range(nullity))
        assert cp[nullity] == pseudodet > 0
        assert self.det_m == determinant(self.m)
        assert pseudodet == self.det_m * self.det_h
        trace_ap_from_cache = self.trace_g - sum((self.h_inv[i][j] * self.j[j][i]
                                                for i in range(len(b)) for j in range(len(b))), F(0))
        assert trace_ap_from_cache == sum(ap[i][i] for i in range(n))
        self.checks += 1

    def summary(self):
        counts = {}
        for event in self.events:
            counts[event["kind"]] = counts.get(event["kind"], 0) + 1
        return {"name": self.name, "dimension": self.n, "verified_states": self.checks,
                "logical_updates": len(self.events), "event_counts": counts,
                "elementary_updates": self.entry_updates,
                "three_block_replicated_updates": self.replicated_entry_updates,
                "nonsymmetric_safe_intermediates": self.nonsymmetric_intermediates,
                "cache_checks": self.cache_checks,
                "rank_two_woodbury_updates": self.woodbury_updates,
                "anchor_borderings": self.anchor_borderings,
                "anchor_principal_deletions": self.anchor_deletions,
                "events": self.events}


def run_checks():
    results = []
    # A required subtlety: the anchor removed on insertion need not lie in supp u.
    s = ReferenceStructure([[1, -1], [-1, 1]], "anchor_outside_sparse_update_support")
    s.update([1, 0], 1)
    assert s.events[-1]["anchor_outside_update_support"]
    s.update([1, 0], -1)
    assert s.events[-1]["kind"] == "rank_decrease"
    results.append(s.summary())

    # Naive row-major writes cross a singular matrix, despite SPD endpoints.
    start = matrix([[1, 0], [0, 2]])
    f = outer([F(1), F(2)])
    naive = [row[:] for row in start]
    singular_step = None
    for i in range(2):
        for j in range(2):
            naive[i][j] += f[i][j]
            if determinant(naive) == 0:
                singular_step = [i, j]
    assert singular_step == [1, 0]
    s = ReferenceStructure(start, "safe_detour_around_naive_singularity")
    s.update([1, 2], 1)
    s.update([1, 2], -1)
    results.append(s.summary())

    # Kernels of dimension zero through n, with a changing coordinate transversal.
    s = ReferenceStructure(zeros(4), "zero_to_full_rank_and_back")
    vectors = [[1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1], [1, 0, 0, 0]]
    for u in vectors:
        s.update(u, 1)
    assert not s.anchors
    for u in [vectors[1], vectors[3], vectors[0], vectors[2]]:
        s.update(u, -1)
    assert len(s.anchors) == 4
    s.update([0, 0, 0, 0], 1)
    results.append(s.summary())

    rng = random.Random(20261202)
    for n in [3, 4, 5, 6]:
        s = ReferenceStructure(zeros(n), "seeded_sparse_gram_%d" % n)
        active = []
        for step in range(16):
            if active and (step >= 10 or rng.random() < 0.30):
                k = rng.randrange(len(active))
                u, weight = active.pop(k)
                s.update(u, -weight)
            else:
                support = rng.sample(range(n), rng.randint(1, min(3, n)))
                u = [0] * n
                for i in support:
                    u[i] = rng.choice([-2, -1, 1, 2])
                weight = rng.choice([F(1), F(2), F(1, 2), F(2, 3)])
                active.append((u, weight))
                s.update(u, weight)
        for u, weight in active:
            s.update(u, -weight)
        assert s.a == zeros(n)
        results.append(s.summary())

    kinds = {}
    for result in results:
        for k, count in result["event_counts"].items():
            kinds[k] = kinds.get(k, 0) + count
    assert all(kinds.get(k, 0) for k in ["rank_increase", "rank_decrease", "positive_rank_preserving", "negative_rank_preserving", "no_op"])
    return {
        "status": "all exact assertions passed",
        "backend": "dense Fraction Gaussian elimination; reference only, not the asymptotically fast data structure",
        "seed": 20261202,
        "checks": ["coordinate anchor identity G_BB=I", "rank-changing repairs before singular updates",
                   "anchor outside update support", "all elementary detour matrices have positive symmetric part",
                   "three diagonal copies remain nonsingular during separate updates",
                   "three-block inverse yields G, -G^2, G^3", "four Moore-Penrose equations",
                   "orthogonal projector identities", "pseudo-determinant from independent characteristic-polynomial expansion",
                   "determinant lemma tracker", "zero matrix convention pdet(0)=1",
                   "rank-two H update and rank-three J update from inverse-power strips",
                   "2-by-2 Woodbury update of H inverse and determinant",
                   "anchor Schur-complement bordering and principal inverse deletion",
                   "trace(A+) = trace(G) - trace(H inverse J)",
                   "cache identities with temporarily redundant anchors"],
        "naive_update_singular_at_entry": singular_step,
        "cases": len(results),
        "verified_states": sum(r["verified_states"] for r in results),
        "logical_updates": sum(r["logical_updates"] for r in results),
        "elementary_updates": sum(r["elementary_updates"] for r in results),
        "replicated_entry_updates": sum(r["three_block_replicated_updates"] for r in results),
        "cache_checks": sum(r["cache_checks"] for r in results),
        "rank_two_woodbury_updates": sum(r["rank_two_woodbury_updates"] for r in results),
        "anchor_borderings": sum(r["anchor_borderings"] for r in results),
        "anchor_principal_deletions": sum(r["anchor_principal_deletions"] for r in results),
        "event_counts": kinds,
        "results": results,
    }


if __name__ == "__main__":
    report = run_checks()
    output = Path(__file__).resolve().parents[1] / "verification" / "psd_checks.json"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({key: value for key, value in report.items() if key != "results"}, indent=2))
    print("Saved", output)
