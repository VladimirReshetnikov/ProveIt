# Source and novelty audit

## User-selected repository

Inspected via the GitHub connector, using the `main` branch of `VladimirReshetnikov/ProveIt`:

- [`docs/theorems`](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems): directory and main README (blob `a374425f83fd7c6d09a6801251ec96fa0ae5bcd5`), with targeted selection of matrix and tensor results.
- [`docs/theorems/web`](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web): directory and README (blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`), including OpenAI index and entries 107, 108 and 379. The web index names the vendor snapshot commit.
- [`107/lean.md`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/lean.md): blob `220829f364c2ef0ddac333f1f611fa5f50fc1535`.
- [`379/lean.md`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/lean.md): blob `c2802f8ff071abfd34153f02e615880af1e6e360`.
- [`379.6 statement catalog`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md): blob `03bd503e376165221cec01f6d41f6672a0232268`; square law, finite rank lower bound, rectangular lower bounds and generic-chart bilinearization.
- [`asymptotic_sum_formula/IMPORTED_INPUT.md`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/asymptotic_sum_formula/IMPORTED_INPUT.md): blob `865e21c6b69304f76ec3eb959a2cc038e9f12c7e`.
- [`asymptotic_sum_formula/paper/paper.tex`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/asymptotic_sum_formula/paper/paper.tex): blob `7fab5eef0c437e5b5d4e0fdb051f63b4f440f40c`; Theorem 3.2 (Input R) and Appendix A are the exact asymptotic-rank formulation and its stated equivalence to the arithmetic exponent.
- Targeted comparison with catalog package READMEs `principal_angle_complexity_2026-12-03`, `spectral_moment_hiding_2026-12-03`, `trace_invariant_complexity`, and other tensor packages, including `tensor_three_cluster_research`, `circumradius_law_2026-12-02`, `proveit_graph_tensor_rank_hardness`, `gorenstein_tensor_complexity_2026-12-02`, `coarsening_spectrum_research`, `tree_tensor_activation`, `cubical_tensor_conversion`, `tensor_order_universality` and `universal_tensor_sources`. These were inspected for topic selection, not used as additional proof premises. The main and web catalogs are large; this was a targeted audit, not a full reading of every file.

## Sole recent numerical premise

Over every field, writing the three nonnegative arguments in decreasing order x >= y >= z, the exact rectangular exponent is

    Omega(x,y,z) = x+y+max(0,(x+y)*z-x*y)^2/(4*x*y*z),

with the correction zero on coordinate planes. Input R gives `log asymptotic_rank(M(a,b,c)) = Omega(log a,log b,log c)` and the corresponding arithmetic upper exponent. The exact exponent is attributed to OpenAI's snapshot `3344da59991ed94f9ba711217b29c1d760badfa6`:

- [Scope note](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/107.md)
- [Comparator declaration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixExponent.lean#L121-L131)
- [Linked proof development](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean)

The comparator is a statement file (its displayed declaration ends in `sorry`, as explicitly noted in the imported-input file); the catalog separately links the proof development. No independent Lean build or verification of that development was performed. The exact rectangular premise is stronger than the printed square theorem and is needed for the exact intermediate curve. It is accepted in accordance with the request.

## Classical background and targeted literature comparison

- D. Bini, *Relations between exact and approximate bilinear algorithms. Applications*, Calcolo 17 (1980), 87–97: interpolation and the usual inequality between geometric border rank and asymptotic rank over an algebraically closed field.
- P. Bürgisser, M. Clausen, M. A. Shokrollahi, *Algebraic Complexity Theory*, Springer (1997).
- A. Schönhage, *Partial and total matrix multiplication*, SIAM J. Comput. 10 (1981), 434–455, [DOI](https://doi.org/10.1137/0210032). Classical partial-to-total compression.
- [ECCC TR26-298](https://eccc.weizmann.ac.il/report/2026/298/), 2026, Theorem 2.11: indexed excerpt on general partial/weighted multiplication volume; mentions Schönhage and Vrana's previous compression results. The excerpt was inspected, not the full paper. A volume-only lower bound is different from controlling the two outer dimensions while preserving the inner dimension.
- J. Alman, B. Li, [*Asymptotic Rank Speedup Theorems, Revisited*](https://arxiv.org/abs/2605.21738), CCC 2026, [HTML conference version](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.36/LIPIcs.CCC.2026.36.html): discussion of robustness to small codimension restrictions of direct sums of multiplication tensors. This is relevant prior work, but does not establish the present claimed arbitrary-output-space optimal curve in the inspected passage.

External searches also found recent exact weighted cycle graph-tensor ranks (Wang et al., arXiv:2611.37796), so that topic was not selected. No such graph-tensor premise is needed in the proof.

## Claimed contribution and limitations

The new proposed combination is the arbitrary-output-space torus degeneration, shape-sensitive entropy compression with fixed inner dimension, sharp all-field sketch optimization, and product-space equality classification. The independent pieces (torus limits, type classes, hashing, covers, compression and bilinearization) are not asserted to be novel as general techniques. This is a targeted novelty comparison; no exhaustive priority or peer-review claim is made.
