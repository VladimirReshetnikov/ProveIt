# Source provenance and comparison

Accessed December 2, 2026, through the GitHub connector. The main branch head reported during the session was `fff3ffd8529dc59ef93f587fac0a1dd5186b9d03`. Files were fetched individually from `main`; the blob IDs below identify those actual returned contents. No repository edits were made.

## Catalogs inspected

- [ProveIt main theorem index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md), blob `e4298dfad69400ce6ed893f48ef73fa7d97d2d56`.
- [Web theorem catalog](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md), blob `985b403abcdc6749a166aefe6a974b19fb85d911`. Its own source snapshot is December 1, 2026.
- [Anthropic fine-grained algorithms statements](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md), blob `d7324932a038d53bf3eb03702dede6b15c693127`. **AF-F16 (Corollary 31)** is the exact imported premise. AF-F08/Theorem 17 is the inspiration for the prime-selection and residue-lifting steps, not an additional black-box assumption. AF-F14 is the concrete entry-query theorem but is not needed for the optimized exponents. The web catalog pins its Anthropic source to `487d55985d80f85f6b749248c513ec43eae38336`.
- [OpenAI theoretical computer science index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/README.md), blob `40b5c60b1e36e1288be84d5cc0bc0a0b2b353067`. Several family synopses (113, 114, 120, 130, 138) were consulted during topic selection. No OpenAI theorem is needed by this proof.

## Closest local work (READMEs consulted)

All paths below are relative to `docs/theorems/packages/theoretical-computer-science/` in ProveIt.

- [quantile_product_research](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/quantile_product_research): real costs; randomized preprocessing, exact answers, simultaneous high-probability time guarantee; preprocessing and space soft-O(n^(3-7/3000)); online query soft-O(n^(1-7/3000)) on the good event. The present batch theorem instead has deterministic worst-case time and polynomial-bit integer costs. The prior preprocessing exponent is numerically better, and the prior online capability is not reproduced here.
- [weighted_range_quantile_research](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/weighted_range_quantile_research): orthogonal weighted path queries and bottleneck quantiles, not the pairwise-sum threshold problem.
- [proveit_asymptotic_complexity_2026-12-01_2](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/proveit_asymptotic_complexity_2026-12-01_2): capped witness reporting and fixed-support dynamic weights; our equality computation aggregates all ties, regardless of their number, without reporting their identities.
- [model_checking_tropical_shapley_apsp_2026-12-01](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/model_checking_tropical_shapley_apsp_2026-12-01): min-plus convolution and small-weight APSP, not the weighted gradient computation.

## Related public papers

1. Alman and Vassilevska Williams, *Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs* (2026), [abstract](https://arxiv.org/abs/2610.06783), [HTML full text](https://arxiv.org/html/2610.06783v1). Section 1.2 already states truly subcubic algorithms for #Exact Triangle and min-plus witness counts. Theorem 17 proves deterministic prime selection and residue lifting for decision; Corollary 31 gives the parameterized thin entry index. This work adapts the former and assumes the latter.
2. Chan, Vassilevska Williams and Xu, *Fredman's Trick Meets Dominance Product: Fine-Grained Complexity of Unweighted APSP, 3SUM Counting, and More* (STOC 2023), [arXiv:2303.14572](https://arxiv.org/abs/2303.14572). The abstract gives equivalences between decision/value and natural counting problems, and an O(n^3.83) exact unrestricted-integer shortest-path counting algorithm. Modular word-size arithmetic in this note is a different output model; no improvement claim over that exact-integer bound is made.
3. Chan and Xu, *Simpler Reductions from Exact Triangle* (SOSA 2024), [arXiv:2310.11575](https://arxiv.org/abs/2310.11575). Prior deterministic exact-triangle reductions use reference witnesses and Fredman's trick. Heavy/light grouping and bit decomposition are classical ingredients, not new in themselves.

The comparison was targeted, not exhaustive. It supports a candidate extension and explicit proof, not a claim of absolute priority, independently verified breakthrough, or best-known APSP exponent. Source claims are accepted per the task; the upstream formalization was not rebuilt.
