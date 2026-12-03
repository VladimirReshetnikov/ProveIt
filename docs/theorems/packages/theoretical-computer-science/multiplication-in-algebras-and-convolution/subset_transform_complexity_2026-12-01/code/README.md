# Reference implementation and the fast primitive boundary

`subset_algebra.py` is a small exact implementation of the reductions proved in the paper. All tables use increasing binary-mask order; the empty subset is entry zero. Polynomial coefficient lists use ascending powers.

The central replaceable entry point is:

```python
subset_product(a, b, modulus=None, cutoff=None)
```

With no modulus, calculations use Python integers or caller-supplied exact scalar types. With a prime modulus they compute in the corresponding prime field. Algebraic identities also hold modulo composite integers, although the imported fast field-circuit theorem does not provide a general-ring bound.

The delivered implementation uses ordinary butterfly zeta transforms and quadratic rank-polynomial multiplication. Its full multiplication cost is `O(n^2 2^n)` arithmetic operations. To obtain the paper's improved circuit complexity, the `3(n+1)` transforms and the short polynomial products in that routine must be replaced by the accepted source circuits. No such replacement is represented as implemented or benchmarked here.

Every higher-level routine uses this multiplication interface. `transpose_product` is exactly complement–multiply–complement. `partition_profile` explicitly reverses the shared kernel recurrence; it does not invoke symbolic differentiation or interpolation.

For a graph, weights are `(u, v, w)` with `0 <= u < v < n`. Parallel edges are supported; loops are excluded by this convenience interface. A hyperedge is `(mask, w)` with a nonzero vertex mask; singleton and repeated hyperedges are supported.

The graph initialization has `O(2^n+n^2)` field-operation cost. Hypergraph initialization uses a multiplicative subset transform and has `O(n 2^n+m)` field-operation cost, plus reading the actual incidence encoding.
