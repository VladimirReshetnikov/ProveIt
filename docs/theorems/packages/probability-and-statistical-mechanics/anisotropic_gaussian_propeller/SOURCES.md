# Source audit and dependencies

Inspected through GitHub on December 2, 2026:

- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems — directory and package index. The initially inspected README blob was `0e27d0c72f87296dde2768a82ccdacdc537594f2` (265 packages; 1955 listed theorem/proposition/corollary environments). The main branch advanced during this task; a later README retrieval had blob `e77f14dca6c525c2247b10dc4cce616b5c4dec78`. No match for propeller/anisotropic Gaussian partition/noise stability appeared in the later package-title index. This is not a search of every full proof.
- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web — directory and README blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` (December 1 snapshot of the vendor catalog, plus the two December 2 Hexagon catalogs). Inspected the vendor README indexes for OpenAI, Anthropic and AxiomMath and sampled several relevant statement files. The full theorem collection was not read line by line.
- **Primary source**: https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/convex-and-metric-geometry/096-the-gaussian-propeller-conjecture/096.1-the-gaussian-propeller-bound-in-every.md — blob `b03ae578725216104d13cf51c5d3880616a5be4c`.
- Pinned upstream: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Gaussian-Propeller-Bound-in-Every-Dimension-September-24-2026/build/main.tex — Theorem `thm:main`, Lemma 2.1. The catalog gives the unweighted bound for every finite partition of standard Gaussian space, with empty cells allowed: sum of squared unnormalized centroid norms <= 9/(8*pi), sharp for d>=2 and k>=3. This exact theorem is the assumed dependency of Section 4 and the corresponding leading high-noise consequence. The weighted coalescence and score-replacement methods in Section 2 are proved anew, inspired by the upstream Gaussian partition method. The rank-two formula itself does not invoke the unweighted theorem as a black box.

Other inputs and related work:

- C. Borell, Geometric bounds on the Ornstein–Uhlenbeck velocity process (1985), https://doi.org/10.1007/BF00532234. Used only for the fixed-mass, positively isotropic correlated Gaussian same-set probability inequality; half-spaces maximize it. Our anisotropic comparison follows by Hermite spectral ordering.
- S. Heilman, A. Jagannath, A. Naor (2013), https://doi.org/10.1007/s00454-013-9530-0, historical propeller result.
- S. Heilman, On the Propeller Conjecture, https://arxiv.org/abs/2610.32158, related all-dimensional isotropic equality classification (not used).
- M. Kang, Dimension- and label-uniform stability of Gaussian propellers, https://mathdb.com/abs/2611.00120, related conditional isotropic stability (not used).
- R. van Rijn, Quantitative Gaussian Simplex Stability at Small Positive Correlations, https://hexagonmath.org/2611.01281v1, related fixed equal-mass isotropic noise stability problem (not used).

Targeted web searches for anisotropic propeller, weighted centroid Gaussian partitions, Gaussian maxima with anisotropic moment constraints, and small-correlation partition stability yielded the preceding related results, but no identified duplicate of the rank-two formula or cubic instability. That is limited evidence of novelty, not a priority certification. No repository changes were made.
