# Source inventory and dependency boundaries

## Repository inspection (GitHub connector, December 2, 2026)

- [ProveIt theorem index](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems). Inspected the package index in `README.md` (blob `383fb84b722c9f7e72cb7bb46520b70d803d9509`), which reported 324 packages and 2263 theorem/proposition/corollary statements. Used its titles to screen related graph-tensor, tensor-conversion and matrix multiplication work. Not every package or proof was read.
- [Web README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md), blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`. Inspected the OpenAI computer-science index, family 379 and related families, Anthropic's fine-grained algorithms and arithmetic lower-bound statements, and the TeX of the Hexagon complexity survey (`hexagon_complexity_catalog.tex`, blob `ae5b0eff3dfa8c66ec0da52249b22a640444242e`). These helped select the question; only the following two catalogued results are necessary premises.
- **I1:** [Family 379.6](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md), blob `03bd503e376165221cec01f6d41f6672a0232268`. All-field square matrix multiplication exponent 9/4. We use its equivalent asymptotic bilinear-rank formulation, not an exact rectangular formula. [Pinned upstream manuscript](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026).
- **I2:** [Family 379.1](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.1-euclidean-geometry-in-the-asymptotic.md), blob `f6a58c284d1bd7de5a938ce2659547c8286bfc15`. Curvature theorem: spectral spaces extend into Hadamard spectral spaces. We use the induced Ptolemy inequality for spectral wire distances. [Pinned upstream manuscript](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026).

## Additional recent input and related work (targeted public literature search)

- **I3:** H. Zhou, *Asymptotic Rank of Weighted Graph Tensors via Completely Positive Bounds*, [arXiv:2610.34273v3](https://arxiv.org/abs/2610.34273v3). Complete-graph upper bound Gamma(K_N) <= N^2/4 over every field. This separate recent result is an extra premise. In the paper we derive the quadratic mass inequality by grouping vertices of K_N.
- Z. Wang, Y. Cao, H. Li, X.-S. Gao, *Three-Block Bounds for the Asymptotic Rank of Weighted Graph Tensors*, [arXiv:2611.37796v1](https://arxiv.org/abs/2611.37796v1). Proposition 3 states the relevant spectral geometry representation and mass inequality. Section 7.2 has a related exact saturation observation. We do not use a general exact three-block formula, the two-deletion conjecture, or an unproved classification of spectral metrics.

## Classical inputs

- V. Strassen, *The asymptotic spectrum of tensors*, J. Reine Angew. Math. 384 (1988), 102–152. Spectral maximum formula.
- P. Austrin, R. O'Donnell, L.-Y. Tan and J. Wright, *New NP-hardness results for 3-Coloring and 2-to-1 Label Cover*, [arXiv:1210.5648](https://arxiv.org/abs/1210.5648), Theorem 1.1. Perfect-completeness Max-3-Cut gap hardness. The note uses the weaker fixed soundness 19/20.
- S. Hoory, N. Linial and A. Wigderson, *Expander graphs and their applications*, Bull. Amer. Math. Soc. 43 (2006), 439–561, §8. The MGG degree-eight construction and eigenvalue bound. Only the bounded-degree extension needs expanders.

## New proof, novelty and reproducibility

The finite geometric synchronization lemma is the substantive new argument in this note. The rational constants, explicit reductions, and use of a compact polynomial-size relaxation are derived in the paper. The targeted literature search located related exact rank-exponent and tensor conversion work but not the precise quantitative coloring-deficit inequality or the resulting known-cut, bounded-degree approximation hardness. Priority is not certified. No new Lean kernel verification or independent verification of the 2026 inputs is claimed.
