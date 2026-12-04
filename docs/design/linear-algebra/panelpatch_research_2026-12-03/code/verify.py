#!/usr/bin/env python3
"""Deterministic, exact semantic and structural verification for PanelPatch.

Run `python3 verify.py`; JSON and text results are written beside this file.
The dense reference uses independent elimination, and small adjugates are
also checked by the permutation definition of a determinant. This suite is
not a timing benchmark or verification of the imported fast kernels.
"""
from __future__ import annotations

import itertools
import json
import random
from pathlib import Path

from panelpatch import PanelPatch, SupportSandbox, determinant_rank_adjugate, identity


def dense_reference(a, p):
    """Independent rank/determinant/inverse oracle with pivot columns."""
    n = len(a)
    x = [[z % p for z in row] for row in a]
    right = identity(n)
    r, det, parity = 0, 1, 1
    for col in range(n):
        pivot = next((i for i in range(r, n) if x[i][col] % p != 0), None)
        if pivot is None:
            continue
        if pivot != r:
            x[pivot], x[r] = x[r], x[pivot]
            right[pivot], right[r] = right[r], right[pivot]
            parity = -parity
        value = x[r][col]
        det = det * value % p
        scale = pow(value, p - 2, p)
        for j in range(n):
            x[r][j] = x[r][j] * scale % p
            right[r][j] = right[r][j] * scale % p
        for i in range(n):
            if i == r:
                continue
            multiple = x[i][col]
            for j in range(n):
                x[i][j] = (x[i][j] - multiple * x[r][j]) % p
                right[i][j] = (right[i][j] - multiple * right[r][j]) % p
        r += 1
    if r < n:
        return 0, r, None
    return parity * det % p, r, right


def det_permutations(a, p):
    n, total = len(a), 0
    for perm in itertools.permutations(range(n)):
        inversions = sum(perm[i] > perm[j] for i in range(n) for j in range(i + 1, n))
        term = -1 if inversions % 2 else 1
        for i, j in enumerate(perm):
            term *= a[i][j]
        total += term
    return total % p


def multiply(a, b, p):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b))) % p
             for j in range(len(b[0]))] for i in range(len(a))]


def edit_dense(a, edits, p):
    out = [row[:] for row in a]
    for i, j, d in edits:
        out[i][j] = (out[i][j] + d) % p
    return out


def submatrix(a, rows, cols):
    return [[a[i][j] for j in cols] for i in rows]


def random_invertible(n, p, rng):
    while True:
        a = [[rng.randrange(p) for _ in range(n)] for _ in range(n)]
        if dense_reference(a, p)[0]:
            return a


COUNTS = {}


def count(key, amount=1):
    COUNTS[key] = COUNTS.get(key, 0) + amount


def assert_certificate(index, v, base, edits, rows, cols, p):
    old_size = len(index.versions)
    cert = index.patch(v, edits, rows, cols)
    final = edit_dense(base, edits, p)
    det, rank, inverse = dense_reference(final, p)
    assert cert.determinant == det
    assert cert.rank == rank
    assert cert.inverse_panel == (None if inverse is None else submatrix(inverse, rows, cols))
    assert len(index.versions) == old_size
    for ell, (i, j, delta) in enumerate(edits):
        varied = list(edits)
        varied[ell] = (i, j, delta + 1)
        det_plus = dense_reference(edit_dense(base, varied, p), p)[0]
        assert cert.gradient[ell] == (det_plus - det) % p
        omitted = edits[:ell] + edits[ell + 1:]
        assert cert.leave_one_out[ell] == dense_reference(edit_dense(base, omitted, p), p)[0]
        count("gradient_and_omission_checks")
    count("patch_certificates")
    count("singular_patch_certificates", int(inverse is None))
    return cert


def assert_sandbox_certificate(sandbox, v, ambient, ii, jj, edits, p):
    """Check the public ambient contract independently of the block lift."""
    old_size = len(sandbox.engine.versions)
    cert = sandbox.patch(v, edits)
    translated = [(ii[i], jj[j], d) for i, j, d in edits]
    final = edit_dense(ambient, translated, p)
    det, rank, inverse = dense_reference(final, p)
    assert cert.determinant == det
    assert cert.rank == rank
    assert cert.inverse_panel == (None if inverse is None else submatrix(inverse, jj, ii))
    assert cert.edits == [(i, j, d % p) for i, j, d in edits]
    lift_cert = sandbox.patch_lift(v, edits)
    assert cert.determinant == sandbox.base_determinant * lift_cert.determinant % p
    assert cert.rank == sandbox.ambient_n - sandbox.engine.n + lift_cert.rank
    assert cert.kernel == lift_cert.kernel
    assert cert.kernel_adjugate == lift_cert.kernel_adjugate
    assert cert.inverse_panel == lift_cert.inverse_panel
    for ell, (i, j, delta) in enumerate(translated):
        varied = list(translated)
        varied[ell] = (i, j, delta + 1)
        det_plus = dense_reference(edit_dense(ambient, varied, p), p)[0]
        assert cert.gradient[ell] == (det_plus - det) % p
        omitted = translated[:ell] + translated[ell + 1:]
        assert cert.leave_one_out[ell] == dense_reference(edit_dense(ambient, omitted, p), p)[0]
        count("sandbox_gradient_and_omission_checks")
    assert len(sandbox.engine.versions) == old_size
    count("ambient_sandbox_patch_certificates")
    count("singular_ambient_sandbox_patch_certificates", int(inverse is None))
    count("nonunit_ambient_determinant_factors", int(sandbox.base_determinant != 1))
    return cert


def test_adjugates():
    cases = [([], 2)]
    for p in [2, 3]:
        cases += [([[v]], p) for v in range(p)]
        cases += [([list(values[:2]), list(values[2:])], p)
                  for values in itertools.product(range(p), repeat=4)]
    rng = random.Random(91273)
    for p in [2, 3, 101]:
        for n in [3, 4]:
            for _ in range(18):
                a = [[rng.randrange(p) for _ in range(n)] for _ in range(n)]
                cases.append((a, p))
                # Force corank at least one and, in some cases, at least two.
                a = [row[:] for row in a]
                a[-1] = a[0][:]
                cases.append((a, p))
                a[-2] = a[0][:]
                cases.append((a, p))
    for a, p in cases:
        det, rank, adj, inverse = determinant_rank_adjugate(a, p)
        expected_det, expected_rank, expected_inverse = dense_reference(a, p)
        assert (det, rank, inverse) == (expected_det, expected_rank, expected_inverse)
        assert det == det_permutations(a, p)
        n = len(a)
        expected_adj = [[((-1) ** (i + j) * det_permutations(
            [[a[r][c] for c in range(n) if c != i] for r in range(n) if r != j], p)) % p
                         for j in range(n)] for i in range(n)]
        assert adj == expected_adj
        count("adjugate_cases")


def test_branching_panels_and_patches():
    rng = random.Random(700139)
    for p in [2, 3, 101]:
        n, b, B = 6, 2, 4
        base = random_invertible(n, p, rng)
        index = PanelPatch(base, p, b, B)
        snapshots = [base]
        current = 0
        attempts = 0
        while len(snapshots) < 101:
            attempts += 1
            # Deep chains, replay from near-boundary ancestors, and arbitrary forks.
            if len(snapshots) < 35:
                parent = current
            elif len(snapshots) < 68:
                parent = 29
            else:
                parent = rng.randrange(len(snapshots))
            i, j, d = rng.randrange(n), rng.randrange(n), rng.randrange(p)
            updated = edit_dense(snapshots[parent], [(i, j, d)], p)
            det, rank, inverse = dense_reference(updated, p)
            before = (len(index.versions), index.micro_marks, index.macro_marks,
                      index.extensions, index.coefficients)
            if not det:
                try:
                    index.update(parent, i, j, d)
                except ValueError:
                    pass
                else:
                    raise AssertionError("singular update accepted")
                after = (len(index.versions), index.micro_marks, index.macro_marks,
                         index.extensions, index.coefficients)
                assert before == after
                count("rejected_updates_failure_atomic")
                continue
            v = index.update(parent, i, j, d)
            assert v == len(snapshots)
            snapshots.append(updated)
            current = v
            assert index.determinant(v) == det
            rs = [rng.randrange(n) for _ in range(rng.randrange(1, n + 2))]
            cs = [rng.randrange(n) for _ in range(rng.randrange(1, n + 2))]
            assert index.panel(v, rs, cs) == submatrix(inverse, rs, cs)
            count("inverse_panels")
            old = rng.randrange(len(snapshots))
            old_inv = dense_reference(snapshots[old], p)[2]
            assert index.panel(old, [0, 4, 0], [5, 1]) == submatrix(old_inv, [0, 4, 0], [5, 1])
            count("historical_panels")
            count("accepted_branch_updates")
            assert attempts < 1000
        # Check every historical full matrix, after further checkpoint promotion.
        for v, snap in enumerate(snapshots):
            det, _, inverse = dense_reference(snap, p)
            assert index.panel(v, range(n), range(n)) == inverse
            assert index.determinant(v) == det
            count("historical_full_inverse_checks")
        index.check_accounting(full=True)
        count("branch_accounting_checks")
        for _ in range(60):
            v = rng.randrange(len(snapshots))
            size = rng.randrange(0, n + 4)
            edits = [(rng.randrange(n), rng.randrange(n), rng.randrange(p)) for _ in range(size)]
            if len(edits) >= 2:
                edits[-1] = edits[0]  # repeated coordinates and repeated parameters
            rows = [0, 2, 0, 5]
            cols = [1, 4, 1]
            assert_certificate(index, v, snapshots[v], edits, rows, cols, p)
        # Empty rows/columns, empty patch, and a cancelling repeated patch.
        assert index.panel(0, [], [1]) == []
        assert index.panel(0, [1, 2], []) == [[], []]
        assert_certificate(index, 0, base, [], [0], [1], p)
        assert_certificate(index, 0, base, [(0, 1, 1), (0, 1, -1)], [2], [2], p)


def test_structural_query_shapes():
    p, n = 101, 8
    index = PanelPatch(identity(n), p, b=2, B=8)
    v = 0
    for _ in range(7):
        v = index.update(v, 0, 0, 1)
    node = index.versions[v]
    micro = node.primary
    chain = index._chain(node.cache[micro])
    h = len(chain)
    t = sum(len(block.right) for block in index._blocks(micro, index._micro(micro).base))
    assert h == 3 and t == 4
    forbidden_names = ["query", "_base_entry", "_selected", "_factors"]
    saved = {name: getattr(index, name) for name in forbidden_names}

    def forbidden(*args, **kwargs):
        raise AssertionError("panel called scalar/full-height backend access")

    for name in forbidden_names:
        setattr(index, name, forbidden)
    before_versions = len(index.versions)
    result = index.panel(v, [0, 1], [0, 1])
    assert result == [[pow(8, -1, p), 0], [0, 1]]
    assert len(index.versions) == before_versions
    trace = index.last_trace[:]
    for name, method in saved.items():
        setattr(index, name, method)
    base_shapes = [(e["stage"], e["shape"]) for e in trace if e["stage"].startswith("base_")]
    assert base_shapes == [("base_panel", [2, 4, 2]),
                           ("base_left", [2, 4, 3]),
                           ("base_right", [3, 4, 2])]
    assert not any(e["shape"] == [3, 4, 3] for e in trace)
    assert [e for e in trace if e["stage"] == "ldu_solve"][0]["shape"] == [3, 3, 2]
    count("no_scalar_or_full_height_access_checks")
    count("three_selected_block_shape_checks")
    # Repeated-index panels also avoid all four forbidden routines.
    for name in forbidden_names:
        setattr(index, name, forbidden)
    assert index.panel(v, [0, 0, 1], [1, 0]) == [[0, pow(8, -1, p)], [0, pow(8, -1, p)], [1, 0]]
    for name, method in saved.items():
        setattr(index, name, method)
    # Count multiplication in both triangular solves, the descriptor
    # scaling, and the final dot product, as well as checkpoint products.
    # Additions and field inversions are excluded on both sides.
    scalar_loop_products = 4 * ((2 * h + 1) * t + h * h + 2 * h)
    panel_products = sum(e["classical_products"] for e in trace)
    assert panel_products < scalar_loop_products
    return {"trace": trace, "classical_panel_product_bound": panel_products,
            "classical_scalar_loop_product_bound": scalar_loop_products,
            "meaning": "Operation-shape certificate for one small instance; not an exponent benchmark."}


def test_singular_ordering_barrier():
    edits = [(0, 0, -1), (1, 1, -1), (0, 1, 1), (1, 0, 1)]
    for p in [2, 3, 101]:
        index = PanelPatch(identity(2), p, 1, 2)
        cert = assert_certificate(index, 0, identity(2), edits, [0, 1], [0, 1], p)
        assert cert.inverse_panel == [[0, 1], [1, 0]]
        assert cert.determinant == -1 % p
        for permutation in itertools.permutations(edits):
            state, singular_seen = identity(2), False
            for edit in permutation[:-1]:
                state = edit_dense(state, [edit], p)
                if not dense_reference(state, p)[0]:
                    singular_seen = True
            assert singular_seen
            count("singular_intermediate_orderings")


def test_sandbox():
    rng = random.Random(44129)
    for p in [2, 3, 101]:
        # The upper-left inverse block is zero, although the full matrix is invertible.
        base = [[0, 1], [1, 0]]
        outer = PanelPatch(base, p, 1, 2)
        sandbox = SupportSandbox.from_index(outer, 0, [0], b=1, B=2)
        assert sandbox.g == [[0]]
        local = 0
        value = 0
        for _ in range(12):
            local = sandbox.update(local, 0, 0, 1)
            value = (value + 1) % p
            a = edit_dense(base, [(0, 0, value)], p)
            det, _, inverse = dense_reference(a, p)
            assert sandbox.determinant(local) == det
            assert sandbox.response(local) == [[inverse[0][0]]]
            count("singular_core_sandbox_queries")
        sandbox.engine.check_accounting(full=True)

        n = 5
        base = random_invertible(n, p, rng)
        outer = PanelPatch(base, p, 1, 3)
        ii, jj = [0, 2], [1, 4]
        sandbox = SupportSandbox.from_index(outer, 0, ii, jj, b=1, B=2)
        deltas = [[[0, 0], [0, 0]]]
        current = 0
        while len(deltas) < 71:
            parent = current if len(deltas) < 25 else rng.randrange(len(deltas))
            i, j, d = rng.randrange(2), rng.randrange(2), rng.randrange(p)
            delta = edit_dense(deltas[parent], [(i, j, d)], p)
            full_edits = [(ii[r], jj[c], delta[r][c]) for r in range(2) for c in range(2)]
            candidate = edit_dense(base, full_edits, p)
            det, _, inverse = dense_reference(candidate, p)
            before = len(sandbox.engine.versions)
            if not det:
                try:
                    sandbox.update(parent, i, j, d)
                except ValueError:
                    pass
                else:
                    raise AssertionError("singular sandbox update accepted")
                assert len(sandbox.engine.versions) == before
                count("rejected_sandbox_updates")
                continue
            v = sandbox.update(parent, i, j, d)
            assert v == len(deltas)
            deltas.append(delta)
            current = v
            assert sandbox.determinant(v) == det
            assert sandbox.response(v) == submatrix(inverse, jj, ii)
            count("branched_sandbox_queries")
        for v, delta in enumerate(deltas):
            full_edits = [(ii[r], jj[c], delta[r][c]) for r in range(2) for c in range(2)]
            det, _, inverse = dense_reference(edit_dense(base, full_edits, p), p)
            assert sandbox.determinant(v) == det
            assert sandbox.response(v) == submatrix(inverse, jj, ii)
            assert sandbox.entry(v, 1, 0) == inverse[jj[1]][ii[0]]
            count("historical_sandbox_queries")
        sandbox.engine.check_accounting(full=True)
        for v in range(0, len(deltas), 3):
            delta = deltas[v]
            ambient = edit_dense(base, [(ii[r], jj[c], delta[r][c])
                                       for r in range(2) for c in range(2)], p)
            edits = [(rng.randrange(2), rng.randrange(2), rng.randrange(p))
                     for _ in range(rng.randrange(6))]
            if len(edits) >= 2:
                edits[-1] = edits[0]
            assert_sandbox_certificate(sandbox, v, ambient, ii, jj, edits, p)
        # Opening a sandbox from a local historical state preserves the
        # original ambient dimension, not the dimension of either lift.
        v = 37
        delta = deltas[v]
        ambient = edit_dense(base, [(ii[r], jj[c], delta[r][c])
                                   for r in range(2) for c in range(2)], p)
        nested = sandbox.subsandbox(v, [1], b=1, B=2)
        assert nested.ambient_n == n
        assert nested.determinant(0) == dense_reference(ambient, p)[0]
        assert nested.response(0) == submatrix(dense_reference(ambient, p)[2], [jj[1]], [ii[1]])
        for d in [0, 1, -1, p // 2]:
            cert = assert_sandbox_certificate(nested, 0, ambient, [ii[1]], [jj[1]], [(0, 0, d)], p)
            if cert.determinant:
                w = nested.update(0, 0, 0, d)
                assert nested.determinant(w) == cert.determinant
                assert nested.response(w) == cert.inverse_panel
            else:
                before = len(nested.engine.versions)
                try:
                    nested.update(0, 0, 0, d)
                except ValueError:
                    pass
                else:
                    raise AssertionError("singular nested update accepted")
                assert len(nested.engine.versions) == before
            count("nested_sandbox_checks")
        # The local sandbox also permits hypothetical singular patches.
        local_edits = [(0, 0, 1), (1, 1, 1), (0, 0, -1)]
        s, g = 2, sandbox.g
        m = identity(2 * s)
        for i in range(s):
            for j in range(s):
                m[i][s + j] = -g[i][j] % p
        assert_certificate(sandbox.engine, 0, m,
                           [(s + i, j, d) for i, j, d in local_edits],
                           [0, 1], [2, 3], p)
        empty = SupportSandbox([], p)
        assert empty.response(0) == []
        assert empty.determinant_ratio(0) == 1
        empty_ambient = SupportSandbox.from_index(outer, 0, [], b=1, B=2)
        assert empty_ambient.ambient_n == n
        assert_sandbox_certificate(empty_ambient, 0, base, [], [], [], p)
        count("empty_sandbox_checks")


def test_nonzero_singular_core():
    # A 3-cycle has an invertible ambient matrix, but its selected inverse
    # core is nonzero nilpotent: G=[[0,1],[0,0]]. The bottom-left correction
    # Delta[1,0]=-1 makes det(I+G Delta)=0 and must be rejected.
    base = [[0, 0, 1], [1, 0, 0], [0, 1, 0]]
    for p in [2, 3, 101]:
        outer = PanelPatch(base, p, 1, 3)
        sandbox = SupportSandbox.from_index(outer, 0, [0, 1], b=1, B=2)
        assert sandbox.g == [[0, 1], [0, 0]]
        assert sandbox.ambient_n == 3 and sandbox.engine.n == 4
        cert = assert_sandbox_certificate(sandbox, 0, base, [0, 1], [0, 1], [(1, 0, -1)], p)
        assert (cert.determinant, cert.rank, cert.inverse_panel) == (0, 2, None)
        assert cert.gradient == [1] and cert.leave_one_out == [1]
        before = len(sandbox.engine.versions)
        try:
            sandbox.update(0, 1, 0, -1)
        except ValueError:
            pass
        else:
            raise AssertionError("nonzero singular-core rejection failed")
        assert len(sandbox.engine.versions) == before
        count("nonzero_singular_core_rejections")
        # Every other coefficient position can be changed independently;
        # their combined three-edit path remains nonsingular in every field.
        v, ambient = 0, base
        for i, j in [(0, 0), (0, 1), (1, 1)]:
            cert = assert_sandbox_certificate(sandbox, v, ambient, [0, 1], [0, 1], [(i, j, 1)], p)
            v = sandbox.update(v, i, j, 1)
            ambient = edit_dense(ambient, [(i, j, 1)], p)
            assert cert.determinant == sandbox.determinant(v) == 1
            assert sandbox.response(v) == cert.inverse_panel
            count("nonzero_singular_core_accepted_updates")


def test_certified_initialization():
    # Confirm the sandbox constructor never invokes Gaussian elimination.
    import panelpatch
    import branchwood
    original = panelpatch.invdet
    original_backend = branchwood.invdet

    def forbidden(*args, **kwargs):
        raise AssertionError("certified sandbox initialization used elimination")

    panelpatch.invdet = forbidden
    branchwood.invdet = forbidden
    try:
        sandbox = SupportSandbox([[0, 1], [0, 0]], 101, B=2)
        assert sandbox.response(0) == [[0, 1], [0, 0]]
    finally:
        panelpatch.invdet = original
        branchwood.invdet = original_backend
    count("certified_initialization_no_elimination")


def main():
    test_adjugates()
    test_branching_panels_and_patches()
    shapes = test_structural_query_shapes()
    test_singular_ordering_barrier()
    test_sandbox()
    test_nonzero_singular_core()
    test_certified_initialization()
    report = {"status": "PASS", "fields": [2, 3, 101],
              "fixed_seeds": [91273, 700139, 44129], "checks": COUNTS,
              "shape_certificate": shapes,
              "limitations": ["Classical exact prime-field arithmetic only.",
                              "No implementation or timing validation of the imported fast kernels.",
                              "The executable is not a Lean/Rocq formalization."]}
    root = Path(__file__).resolve().parent
    (root / "verification.json").write_text(json.dumps(report, indent=2) + "\n")
    lines = ["PanelPatch exact verification: PASS", "Fields: GF(2), GF(3), GF(101)", ""]
    lines.extend(f"{key}: {value}" for key, value in sorted(COUNTS.items()))
    lines += ["", "Selected checkpoint products: 2x4x2, 2x4x3, 3x4x2.",
              "No scalar inverse query or full-height factor access in the panel routine.",
              "The 3x4x3 internal cross-product is absent.",
              "Classical multiplication count on this instance: 100 vs 172 scalar-loop products.",
              "This is exact algebra/structure verification, not a fast-kernel benchmark."]
    text = "\n".join(lines) + "\n"
    (root / "verification.txt").write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
