# Proof audit

## Critical steps checked

1. Cycle length ℓ≥3 ensures the shift and transpose occupy disjoint block locations and have zero diagonal. Their norm is at most 2, giving positive definiteness uniformly over edge rotations for η<1/2. Identity padding changes each moment by exactly r.
2. W^h has zero diagonal blocks unless ℓ divides h. At ±ℓ its trace is ℓ·tr(H), because cyclic rotations and transpose preserve trace. This gives the precise first variable moment coefficient 2ℓη^ℓ.
3. Each smooth gate has only boundedly many new bilinear rank-one products per pair and direct triple products. All other cubic terms are collected into the span of these pair products tensored with arbitrary linear forms. Grouping by pair product is essential: it prevents a quadratic-in-circuit-size rank estimate. No assumption about bounded gate derivatives is used.
4. The finite comparison tree is restricted to a nonempty relatively open cell in the rotation-parameter manifold. Identically-zero tests take the zero branch; other tests have a nonempty open subpatch of strict sign. Thus no differentiability of branching is required and an identity base point need not be regular.
5. At that cell, prefix products G_i give separated edge rotations G_i^{-1}exp(t K)G_{i+1}. The inputs have only first single-group jets. The holonomy mixed jet is tr(XYZ H_aa) because the three skew blocks multiply to precisely the (a,a) block XYZ. The compression H_aa is invertible on the chosen neighborhood. Its use is an invertible linear transformation of one tensor factor, not an uncharged algorithmic matrix product.
6. In the alternating cycle, S and T are involutions with equal ±1 multiplicities. A reduced nonempty alternating word has zero trace before a full winding. At length 2k only the fully selected word reaches a full winding. This fixes the low joint moments exactly, with first varying term 2k δ^(2k) tr H. The product determinant is (1−δ²)^N independent of holonomy. The projection case is δ=1 with normalization 4^(-j).
7. Newton identities have nonzero coefficient on the first unknown power sum because the base field is R. The proof applies directly to the coefficient target. Matrix products have uniform division-free upper algorithms from the imported asymptotic rank and fixed-size recursion.

## Limitations

- The numerical exponent depends on the stated catalogued theorem 379.6, accepted as instructed; it is not independently verified. The transfer itself is an ordinary mathematical proof.
- All results concern exact scalar computations with bounded arity and C³ primitives. Approximate numerical or bit-cost models are not covered.
- Lower bounds are independent of η or δ as long as positive; signal sizes shrink with these parameters, so this is not a numerical approximation lower bound.
- For growing ℓ or k, the finite-size lower bound remains valid, but matching exponents are not asserted. No endpoint O(N^(9/4)) algorithm is claimed.
- Exact finite verification checks rational examples; it cannot verify asymptotic rank. No Lean/Rocq formalization or independent peer review. Novelty search was targeted rather than exhaustive.
- The proof chooses special explicit moment values, not arbitrary feasible moment sequences. It proves hardness on an explicitly parameterized subfamily and thus on the larger promise containing it.

## Build verification

The paper was compiled twice with pdfLaTeX, with no reported overfull or underfull boxes in the final log. All page renders were visually inspected as a contact sheet. `verification.json` records the actual deterministic finite test run.
