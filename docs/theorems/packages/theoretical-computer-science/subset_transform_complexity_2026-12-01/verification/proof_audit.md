# Independent mathematical audit

Two independent reviews of the finished manuscript found no blocking mathematical issue. A third review checked the graph and partition recurrences and supplied independent enumeration tests. The following points were checked explicitly.

These were separate assistant reasoning passes. They are not external human peer review or proof-assistant certification.

## Upper bounds

- **Ranked convolution:** Möbius inversion first isolates exact union. Selecting rank equal to the union size then forces disjointness. Truncation to rank `r` is valid. There are `3(r+1)` transforms; fast short polynomial multiplication does not dominate them.
- **Bell calculus:** the unique block containing the last element proves the one-product Bell recurrence. Joint inverse Bell and normalized unit inversion use two products in one smaller dimension. The geometric sum preserves the full convolution exponent.
- **Whole profiles:** dimension `j` needs only `n-j+1` shifted block-count kernels. The sum of these weighted costs remains `O(M(n))`. The transpose is explicitly complement–multiply–complement, so no characteristic restriction or hidden interpolation is needed.
- **Graph polynomial:** all edge subsets decompose uniquely into connected spanning edge subsets on partition blocks. This gives `a = Bell(c)`, Potts values `Bell(q*c)`, and full component coefficients from the partition profile.
- **Initialization:** products indexed by the largest vertex total only `2^n-1` entries, avoiding a dense-graph factor `n^2 2^n`.
- **Zero and small-characteristic cases:** no division by factorials, by `q`, or by `1+w_e` occurs. Empty graphs, the empty vertex set, zero edge factors, singleton hyperedges, repeated hyperedges, and characteristics two and three are covered.
- **Formal chromatic coefficients:** the inclusion–exclusion identity is established over the integers before field reduction. Finite-field evaluation collisions do not affect formal coefficient correctness.
- **Graph input dependence:** the circuit for each dimension accepts all potential edge weights. Missing edges are zero; chromatic adjacency inputs are negated. It does not receive graph-dependent output constants for free.

## Lower bounds

- **Exact transforms:** `H = L D L^T`, and subset complementation turns transpose zeta into zeta. The source's uniform direct-sum Walsh lower bound therefore transfers to every batch size.
- **Robust transforms:** the polynomial map `A -> A D R A R` sends zeta to Walsh. A rank-r correction creates rank at most `2r`; two feedback systems cascade into a unique, block-triangular system with `2s` states. Polynomial continuity gives the Zariski closure step.
- **Scope of robust errors:** sparse entry errors are not transported because multiplication may densify them. Only the stated low-rank correction is used.
- **Nonlinear maps:** specialization and formal first-order extraction reduce to zeta or Möbius. The deleted empty-input column is restored with `O(J 2^n)` work, so the lower bound is for sufficiently large `n`, uniformly in `J`.
- **Characteristic two:** normalized unit inversion is exactly the identity. Its odd-characteristic lower bound must not be extended.
- **Optimality:** logarithmic exponent `1/2` is matched for zeta, Möbius, and union/intersection convolution only. The paper leaves a gap between `1/2` and `3/2` for disjoint convolution and partition calculus.

## Model and attribution

The paper's field-operation/circuit bounds do not include uniform construction of source constants, bit growth, or numerical precision. Nonlinear lower bounds concern formal polynomial identities, not arbitrary functions on a finite field. Graph-specific lower bounds are not inferred.

The ranked-convolution method, Bell recursion, composition/transposition method, and chromatic application are credited to their established antecedents. The claimed contribution is the stronger exponent derived from the stipulated source and the stated lower-bound transfers. The source theorem itself is assumed, as requested.

## Finite verification

`reference_results.json` records checks of the delivered implementation. `independent_histogram_results.json` and `independent_graph_results.json` come from separately written implementations with naive multiplication and independent enumeration.

These checks establish agreement on the tested finite cases. They do not constitute a proof of the asymptotic statements or a formal verification of the source theorem.
