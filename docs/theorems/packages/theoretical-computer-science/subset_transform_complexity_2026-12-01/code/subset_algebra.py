"""Exact reference algorithms for the accompanying research paper.

The default multiplication backend is CLASSICAL ranked subset convolution.
It uses butterfly transforms and quadratic short polynomial products, so it
does not implement or benchmark the assumed faster Fourier/Toeplitz circuits.
The surrounding reductions use this single replaceable multiplication entry
point. Integers, fractions, and prime-field residues are supported.
"""

from __future__ import annotations


def dimension(a):
    n = len(a).bit_length() - 1
    if not a or len(a) != 1 << n:
        raise ValueError("A table must have positive power-of-two length")
    return n


def red(x, modulus=None):
    return x if modulus is None else x % modulus


def zeta(a, modulus=None, inverse=False):
    """Classical butterfly reference, O(n 2^n) additions."""
    n = dimension(a)
    out = list(a)
    sign = -1 if inverse else 1
    for i in range(n):
        bit = 1 << i
        for s in range(len(a)):
            if s & bit:
                out[s] = red(out[s] + sign * out[s ^ bit], modulus)
    return out


def subset_product_naive(a, b, modulus=None):
    dimension(a)
    if len(a) != len(b):
        raise ValueError("Lengths must agree")
    out = [0] * len(a)
    for s in range(len(a)):
        t = s
        while True:
            out[s] += a[t] * b[s ^ t]
            if t == 0:
                break
            t = (t - 1) & s
        out[s] = red(out[s], modulus)
    return out


def subset_product(a, b, modulus=None, cutoff=None):
    """Classical ranked algorithm; the paper substitutes fast primitives here.

    cutoff=r returns the correct coefficients of sizes <=r and zero above r.
    The reference implementation has O(2^n(n*r+r^2)) field operations.
    """
    n = dimension(a)
    if len(a) != len(b):
        raise ValueError("Lengths must agree")
    r = n if cutoff is None else max(0, min(n, cutoff))
    ranks = [s.bit_count() for s in range(len(a))]
    aa = [[0] * len(a) for _ in range(r + 1)]
    bb = [[0] * len(a) for _ in range(r + 1)]
    for s, k in enumerate(ranks):
        if k <= r:
            aa[k][s], bb[k][s] = a[s], b[s]
    aa = [zeta(row, modulus) for row in aa]
    bb = [zeta(row, modulus) for row in bb]
    cc = [[0] * len(a) for _ in range(r + 1)]
    for k in range(r + 1):
        for i in range(k + 1):
            for s in range(len(a)):
                cc[k][s] = red(cc[k][s] + aa[i][s] * bb[k - i][s], modulus)
        cc[k] = zeta(cc[k], modulus, inverse=True)
    return [cc[k][s] if k <= r else 0 for s, k in enumerate(ranks)]


def transpose_product(a, w, modulus=None):
    """Transpose of b -> a*b: complement, multiply, complement."""
    return subset_product(a, list(reversed(w)), modulus)[::-1]


def bell(f, modulus=None):
    """Weighted unordered set partitions, valid in every characteristic."""
    dimension(f)
    if red(f[0], modulus) != 0:
        raise ValueError("The empty-block weight must be zero")
    if len(f) == 1:
        return [1]
    half = len(f) // 2
    low = bell(f[:half], modulus)
    return low + subset_product(f[half:], low, modulus)


def connected_and_inverse(a, modulus=None):
    """Return inverse Bell transform and normalized subset-product inverse.

    The recursion uses two smaller subset products per dimension.
    """
    dimension(a)
    if red(a[0], modulus) != 1:
        raise ValueError("The empty coefficient must be one")
    if len(a) == 1:
        return [0], [1]
    half = len(a) // 2
    c0, h0 = connected_and_inverse(a[:half], modulus)
    c1 = subset_product(a[half:], h0, modulus)
    h1 = [red(-x, modulus) for x in subset_product(h0, c1, modulus)]
    return c0 + c1, h0 + h1


def partition_kernel(f, phi, modulus=None):
    """All E_phi(f)(S), using shifted block-count weights and no divisions."""
    n = dimension(f)
    if red(f[0], modulus) != 0 or len(phi) != n + 1:
        raise ValueError("Need f[empty]=0 and n+1 block-count weights")
    layer = [[red(x, modulus)] for x in phi]
    for j in range(1, n + 1):
        half = 1 << (j - 1)
        block = f[half : 2 * half]
        layer = [
            layer[s] + subset_product(block, layer[s + 1], modulus)
            for s in range(n - j + 1)
        ]
    return layer[0]


def partition_profile(f, weights=None, modulus=None):
    """All block-count coefficients of a weighted aggregate of subsets.

    Default weights select the full universe. This explicitly transposes the
    shifted-kernel recurrence; it needs no automatic-differentiation package.
    """
    n = dimension(f)
    if red(f[0], modulus) != 0:
        raise ValueError("The empty-block weight must be zero")
    if weights is None:
        weights = [0] * len(f)
        weights[-1] = 1
    if len(weights) != len(f):
        raise ValueError("Lengths must agree")
    layer = [list(weights)]
    for j in range(n, 0, -1):
        half = 1 << (j - 1)
        block = f[half : 2 * half]
        previous = [[0] * half for _ in range(len(layer) + 1)]
        for s, adjoint in enumerate(layer):
            high = transpose_product(block, adjoint[half:], modulus)
            for mask in range(half):
                previous[s][mask] = red(previous[s][mask] + adjoint[mask], modulus)
                previous[s + 1][mask] = red(previous[s + 1][mask] + high[mask], modulus)
        layer = previous
    return [row[0] for row in layer]


def graph_all_edge_subgraphs(n, edges, modulus=None):
    """a(S)=product_{edges in S}(1+w_e), in O(2^n+n^2) field operations.

    Edges are (u,v,weight), with 0<=u<v<n. Parallel edges are allowed.
    """
    factor = {}
    for u, v, weight in edges:
        if not 0 <= u < v < n:
            raise ValueError("Require 0 <= u < v < n")
        factor[u, v] = red(factor.get((u, v), 1) * (1 + weight), modulus)
    a = [1]
    for v in range(n):
        half = 1 << v
        incident = [1] * half
        for mask in range(1, half):
            bit = mask & -mask
            u = bit.bit_length() - 1
            incident[mask] = red(incident[mask ^ bit] * factor.get((u, v), 1), modulus)
        a += [red(a[mask] * incident[mask], modulus) for mask in range(half)]
    return a


def hypergraph_all_edge_subgraphs(n, hyperedges, modulus=None):
    """Multiplicative subset transform; edges are (nonzero vertex mask,weight)."""
    a = [1] * (1 << n)
    for mask, weight in hyperedges:
        if not 0 < mask < 1 << n:
            raise ValueError("Hyperedges must be nonempty subsets")
        a[mask] = red(a[mask] * (1 + weight), modulus)
    for i in range(n):
        bit = 1 << i
        for s in range(1 << n):
            if s & bit:
                a[s] = red(a[s] * a[s ^ bit], modulus)
    return a


def component_data(a, q=None, modulus=None):
    """Connected weights, full-universe component polynomial, optional values."""
    c, _ = connected_and_inverse(a, modulus)
    out = {"connected": c, "coefficients": partition_profile(c, modulus=modulus)}
    if q is not None:
        out["all_induced_values"] = bell([red(q * x, modulus) for x in c], modulus)
    return out


def graph_component_data(n, edges, q=None, modulus=None):
    return component_data(graph_all_edge_subgraphs(n, edges, modulus), q, modulus)


def chromatic_polynomial(n, edges, modulus=None):
    """Return all coefficients in ascending degree, formally even over F_p."""
    weighted = [(min(u, v), max(u, v), -1) for u, v in edges]
    return graph_component_data(n, weighted, modulus=modulus)["coefficients"]


def polynomial_value(coefficients, q, modulus=None):
    result = 0
    for x in reversed(coefficients):
        result = red(q * result + x, modulus)
    return result


if __name__ == "__main__":
    import json
    cycle4 = [(0, 1), (1, 2), (2, 3), (0, 3)]
    print(json.dumps({"graph": "cycle on four vertices", "chromatic_coefficients": chromatic_polynomial(4, cycle4)}, indent=2))
