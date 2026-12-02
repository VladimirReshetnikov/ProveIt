# Provenance, assumptions and novelty audit

## Repository inspection

Repository: https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems

Read via GitHub connector on 2 December 2026. The `main` branch head reported during inspection was `50d8cdcaa47babcab17cc28259fef4e7dda1b960`. Reads were made against `main` at different points, not against a single frozen checkout; the blob hashes below identify the actual file versions observed where available. The directory was actively updated: the initial `RESULTS.md` listing reported `2caa9673cd663dc547df7c0553ceed8d65a37eea`, while the subsequent complete-text scan returned `8bb1d66694d828337e024c011d2d8f7ff82dfbb9` (1,382,187 characters, 26,026 lines). This is a targeted source review rather than a review of every proof.

- [Root index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md): inspected the theoretical computer science package list (110 packages in the returned index), the document structure, and stated verification scope. The initial directory listing gave blob `9c6547ea1baf5ff0ec917af0ae05f00b6a581d50`.
- [Full result catalog](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/RESULTS.md): scanned for online matrix multiplication, latency, lookahead, streaming matrix and preprocessing/query overlaps. Found related static and dynamic query results, not an explicit matching causal latency theorem. This keyword screen does not rule out unnamed equivalents.
- [Web catalog](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md), blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`: read its coverage and source status, and the OpenAI and Anthropic theoretical computer science category indices. Also screened headings in `web/hexagon_complexity_catalog.tex`. The AxiomMath portion is identified in the web index as number theory and is not a dependency.

## Sole nonclassical dependency

The exact division-free rectangular exponent for positive dimension weights is assumed correct, as instructed:

    Omega(u,v,w) = x+y + max(0,(x+y)z-xy)^2/(4xyz)

for sorted x >= y >= z > 0, with value x+y when z=0. In the paper the relevant field is the reals. The theorem is an infimum of admissible exponents for nonuniform formal polynomial straight-line programs. The paper proves the fixed-integer-size equivalence with logarithmic asymptotic tensor rank, rather than treating an exponent definition as a pointwise finite rank lower bound without justification.

- [Family 107, Lean scope note](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/lean.md), blob `220829f364c2ef0ddac333f1f611fa5f50fc1535`, exact formula and model. The note points to upstream proof sources and comparator statements.
- [Family 379, Lean scope note](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/lean.md), blob `c2802f8ff071abfd34153f02e615880af1e6e360`, repeats the formal square, dual and rectangular exponent links.
- [Manuscript 379.6](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md), blob `03bd503e376165221cec01f6d41f6672a0232268`, inspected its tripod-price mechanism and context; this paper uses the full rectangular statement rather than only the square result.
- [Upstream formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/107.md), [comparator statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixExponent.lean#L121-L131), [linked proof development](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean). Upstream links are taken from the retrieved catalog, not from an independent Lean run. The comparator statement is a challenge/scope file; it should not itself be mistaken for a checked proof.
- [Local asymptotic sum formula](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/asymptotic_sum_formula), README blob `e28c0c9cb08a7fac5651e87661f94bc1ba0544a0`; [IMPORTED_INPUT.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/asymptotic_sum_formula/IMPORTED_INPUT.md), blob `865e21c6b69304f76ec3eb959a2cc038e9f12c7e`. This package provides the same input and states the rank/exponent equivalence. The new paper does not require its stronger exact direct-sum formula.

## Related packages screened

- [One scalar retains matrix-multiplication cost](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/scalar_matrix_complexity_2026-12-01), README blob `c8b80ec62be872c1bf17bb5fe1a5a5555171d215`: derivative extraction for scalar determinant/Gram functions. This is a conceptual antecedent, not the causal-window theorem.
- [Exact complexity of low-rank matrix products](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/low_rank_product_research), README blob `f2852517d926ecb0f6f33df8655194cbc15fcd36`: rank-adaptive offline multiplication.
- [Sharp logarithmic amortization for heterogeneous matrix multiplication batches](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/heterogeneous_matrix_batches), README blob `a389b857c5a855a738e42741b8460313b2b8a1b1`: joint asymptotic rank of distinct independent multiplication instances. It does not charge causal windows for repeated queries to the same matrix.
- Some other related package README paths returned 404; no claims about their full content are made. Their titles were present in the retrieved index.

## External context

Targeted web searches on delayed online matrix-vector multiplication, batching, lookahead, preprocessing, algebraic/smooth rank lower bounds found the following relevant antecedents:

- Henzinger, Krinninger, Nanongkai and Saranurak, STOC 2015, [arXiv:1511.06773](https://arxiv.org/abs/1511.06773): Boolean OMv, strict output-before-next-input requirement, dynamic lower bounds.
- Ryan Williams, SODA 2007, [Matrix-vector multiplication in sub-quadratic time](https://www.cs.cmu.edu/~ryanw/mat-vec3.pdf): finite semiring lookups, preprocessing, logarithmic savings; distinct from the continuous scalar-gate model.
- Anand, van den Brand and McCarty, NeurIPS 2025, [arXiv:2502.21240](https://arxiv.org/abs/2502.21240): structured matrix-vector products, VC dimension and pseudodimension. Our result is a worst-case full-open-domain result, not a structured-input lower bound.
- Baur and Strassen (1983), The complexity of partial derivatives, classical arithmetic differentiation. The paper gives an elementary bounded-arity smooth generalization locally, and proves the chain rule bound directly.

No exact predecessor for the full causal exponent curve with arbitrary free smooth preprocessing and scalar outputs was located by these searches. Worldwide priority is unverified. The finite mixed derivative bound and window charging are proved explicitly, not inferred from this negative search. Batching is standard. The numerical exponents are conditional on the user's accepted input; the lower bound in terms of ordinary tensor rank and the strictly sequential endpoint are unconditional in the specified model.

## Proof and verification audit

- Causality: before a selected batch's first arrival, state may depend arbitrarily smoothly on A and on fixed earlier vectors, but not on any selected vector. Different batches use the same execution cell. Each charged round belongs to at most two windows.
- Adaptivity: fixed branch interiors exist densely for finite (and locally closed countable terminating) paths; no unjustified differentiation across a comparison boundary.
- Advice: free A-only initial scalar values have zero mixed derivative. Their first derivatives are arbitrary linear forms, which do not cost tensor rank. Bounded arity controls only the number of rank-one Hessian terms emitted by paid gates.
- Scalar readouts: local reverse differentiation after summing outputs is a virtual circuit, not an actual delayed schedule; it costs O_a(s+b) gates. Distinct non-affine scalar targets each require a distinct evaluation, so b<=s. C^3 online gates make first partials C^2. Preprocessing need only be C^2.
- Symmetry: inverse derivative is surjective on symmetric tangents at all SPD interior points; arbitrary rectangular product directions are embedded in off-diagonal blocks. Odd dimensions discard one coordinate. No lower bound is claimed on a fixed single SPD matrix such as I.
- Rank/exponent: lower bounds use actual tensor rank, then asymptotic rank, with fixed dimensions powered before applying the imported exponent; upper bounds are nonuniform and obtained by padding to fixed exponents.
- Exact arithmetic tests exercise all these finite algebraic identities except the open-cell and asymptotic arguments, which are mathematical proofs. Tests are not a substitute for the assumed exponent or formal proof checking.
