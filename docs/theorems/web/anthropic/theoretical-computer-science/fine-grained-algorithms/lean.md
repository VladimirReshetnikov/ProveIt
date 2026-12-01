# A2. Thin matrix products, 3SUM, APSP, and related algorithms: Lean

[Web catalog](../../../README.md) › [Anthropic](../../README.md) › [Theoretical computer science](../README.md) › [A2](README.md)

Natural-language statements: [`statements.md`](statements.md).

## AF-F01. Theorem 1 — sparse outputs of a thin matrix product

**Proof:** [`ThreeSumApsp.wordRam_theorem_1`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/RunningTimes/Sec1/Theorems1_4.lean). **Statement:** `ThreeSumApsp.WordRam.Items.Theorem_1` in [PaperStatements.lean](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/PaperStatements.lean#L4137).

## AF-F02. Theorem 2 — headline algorithmic consequences

**Lean proofs:** [`wordRam_theorem_2`, `wordRam_theorem_2_graphs`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/RunningTimes/Sec1/Theorems1_4.lean); [five headline proof bridges](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/Statements/EndStatement.lean). **Status:** the integer bounds are stated about the repository's word RAM; the real-RAM running-time claims are not formalized as machine bounds.

## AF-F03. Theorem 3 — online entry queries after subquadratic preprocessing

**Proof:** [`wordRam_theorem_3`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/RunningTimes/Sec1/Theorems1_4.lean). The repository formalizes a space bound in addition to the paper's introductory time statement.

## AF-F04. Theorem 4 — failures of three hinted matrix–vector conjectures

**Proof:** [`wordRam_theorem_4`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/RunningTimes/Sec1/Theorems1_4.lean). **Formal scope:** the matrix-multiplication exponents in the conjectures are arbitrary real parameters satisfying the explicit lower bounds described in AF-F23; they are not defined as infima of running times in Lean.

## AF-F05. Theorem 5 — the original thin-product bound

**Proof:** [`wordRam_theorem_5`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/RunningTimes/Sec2/Theorem5.lean).

## AF-F06. Corollary 15 — lopsided triangles, first bound

**Proof:** [`wordRam_corollary_15`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/RunningTimes/Sec3/Corollary15_16.lean).

## AF-F07. Corollary 16 — lopsided triangles, improved bound

**Proof:** [`wordRam_corollary_16`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/RunningTimes/Sec3/Corollary15_16.lean).

## AF-F08. Theorem 17 — deterministic reduction from Exact Triangle

**Lean coverage:** correctness, instance/query counts, and arithmetic underlying the costs: [`theorem_17`, `theorem_17_scanOrder_exists`, `theorem_17_hashing_sum_sq_le`, `theorem_17_write_cost`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/Sec3/Theorem17.lean). The complete printed running-time reduction is **not** a machine-time theorem in this repository. **Paper statement:** [Theorem 17](https://arxiv.org/html/2610.06783v1).

## AF-F09. Theorem 19 — truly subcubic Exact Triangle

**Proof:** [`wordRam_theorem_19`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/RunningTimes/Sec3/Theorem19.lean); **headline proof:** [`endStatement_theorem_19`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/Statements/EndStatement.lean).

## AF-F10. Theorem 21 — known reductions used by the project

**Lean coverage:** correctness of the component reductions and cost arithmetic, not this printed machine-time reduction in its entirety. See [3SUM reductions](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/Sec3/Theorem21a.lean), [convolution component](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/Sec3/Theorem21a/Convolution.lean), [min-plus and APSP components](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/Sec3/Theorem21.lean), [repeated squaring](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/Sec3/Theorem21b/RepeatedSquaring.lean), and [negative-triangle reduction](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/Sec3/Theorem21b/NegativeTriangle.lean). **Source:** paper §3.4, Theorem 21; this item is explicitly a restatement of known reductions, not claimed as a newly discovered theorem.

## AF-F11. Theorem 22 — precise 3SUM and APSP exponents

**Lean proofs:** [`wordRam_theorem_22_first`, `wordRam_theorem_22_second`, `wordRam_theorem_22_threeSum`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/RunningTimes/Sec3/Theorem22.lean); [headline bridge theorems](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/Statements/EndStatement.lean) `endStatement_theorem_22_3SUM`, `endStatement_theorem_22_MinPlus`, `endStatement_theorem_22_APSP`.

## AF-F12. Theorem 24 — general entry-query tradeoff

**Proof:** [`wordRam_theorem_24`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/RunningTimes/Sec4/Theorem24_25.lean).

## AF-F13. Theorem 25 — general sparse-output tradeoff

**Proof:** [`wordRam_theorem_25`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/RunningTimes/Sec4/Theorem24_25.lean).

## AF-F14. Corollary 26 — the concrete online and offline bounds

**Proofs:** [`wordRam_corollary_26`, `wordRam_corollary_26_wanted`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/RunningTimes/Sec4/Corollary26.lean). This is the detailed concrete result restated in Theorems 1 and 3.

## AF-F15. Theorem 30 — data structure with explicit recursion parameters

**Proofs:** [`wordRam_theorem_30`, `wordRam_theorem_30_wanted`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/RunningTimes/Sec4/Theorem30.lean).

## AF-F16. Corollary 31 — explicit parameterized tradeoff

**Proof:** [`wordRam_corollary_31`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/RunningTimes/Sec4/Corollary31_32.lean).

## AF-F17. Corollary 32 — explicit sparse-output tradeoff

**Proof:** [`wordRam_corollary_32`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/RunningTimes/Sec4/Corollary31_32.lean).

## AF-F18. Theorem 33 — deterministic form of Zwick's reduction

**Source:** **Lean proof:** not provided; the repository explicitly lists this theorem as unformalized and used only as a hypothesis in conditional results.

## AF-F19. Theorem 34 — directed unweighted and small-weight APSP

**Source:** **Lean coverage:** [correctness and exponent arithmetic](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/Sec5/Theorem34.lean); [conditional running-time implication](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/ConditionalTimes/Theorem34.lean). An unconditional machine-time theorem for this result is **not** supplied.

## AF-F20. Theorem 35 — real-input algorithms

**Source:** **Lean coverage:** [cost arithmetic and success/restart statements](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/Sec5/Theorem35.lean); [conditional running-time implication](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/ConditionalTimes/Theorem35.lean). No real-RAM program running-time proof is provided. This is also the real-input half of Theorem 2.

## AF-F21. Corollary 38 — colored comparison counts

**Source:** **Lean coverage:** [`corollary_38_bound`, `corollary_38_correct`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/Sec5/Corollary38.lean) and [conditional time implication](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/ConditionalTimes/Corollary38.lean). The printed real-input running time is not formalized as a machine theorem.

## AF-F22. Corollary 39 — weighted k-cliques

**Proofs:** [`wordRam_corollary_39_zero`, `wordRam_corollary_39_min_max`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/RunningTimes/Sec5/Corollary39.lean); **zero-weight headline bridge:** [`endStatement_corollary_39_zeroWeight`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/Statements/EndStatement.lean).

## AF-F23. Corollary 40 — precise hinted-product statements

**Proofs:** [`wordRam_corollary_40_times`, `wordRam_corollary_40_general_times`, `wordRam_corollary_40_fail`](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/ThreeSumApsp/RunningTimes/Sec5/Corollary40.lean).
