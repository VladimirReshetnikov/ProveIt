# Sources and scope

## ProveIt (GitHub connector, December 2, 2026)

Both requested directories were inspected. Relevant fetched content and blob identifiers:

- [`docs/theorems/README.md`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md): blob `41cf162efb52bcd1da054634aa3538b260762a34`. The local index listed 307 packages at the time of retrieval, including 133 theoretical-computer-science packages. The index was screened for complexity topics and overlap.
- [`docs/theorems/web/README.md`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md): blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`. Inspected the public-catalog structure, including Anthropic, OpenAI, AxiomMath, and the Hexagon catalogs.
- [`docs/theorems/web/hexagon_complexity_catalog.tex`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/hexagon_complexity_catalog.tex): blob `ae5b0eff3dfa8c66ec0da52249b22a640444242e`. Entry **C07**, Hadamard sign-rank and the sharp rank-one-block grid theorem, was the selected seed.
- [`docs/theorems/proveit_consequential_results.tex`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/proveit_consequential_results.tex): blob `8f89e5fe43d43304005b49fb100c017b1e54eee7`. Used as a navigation aid.
- Also inspected the public theoretical-computer-science index, the fine-grained-algorithms statements, and selected local complexity packages on counting, rectangular matrix multiplication, and block structures before selecting sign-rank.

A connector code search for `sign-rank` returned the two Hexagon catalogs; the local README was also screened for sign-rank and projective-incidence package titles. This is a targeted overlap check, not a read of every proof in the collection or an exhaustive scan of the large RESULTS.md catalog.

## Primary mathematical seed

Kazuyuki Amano, *The sign-rank of Sylvester Hadamard matrices is Θ(√N)*, December 2, 2026, [Hexagon record](https://hexagonmath.org/2612.00218v1), [paper](https://hexagonmath.org/pdf/2612.00218v1). Theorem 2 and its proof give the rank-one-grid upper bound and sharpness using Gaussian localization and hyperplane contraction. Theorem 2.1 and Lemma 2.4 of our manuscript generalize these mechanisms to higher-rank blocks. The new arguments are proved, not merely assumed.

## Prior incidence bounds and spectral method

- Noga Alon, Shay Moran, Amir Yehudayoff, *Sign rank versus VC dimension*, COLT 2016, PMLR 49:47–80, [record](https://proceedings.mlr.press/v49/alon16.html), Theorem 5 and Appendix D. Gives the projective lower bound used here and the O(q^(d−1)) upper bound. Their 2014 preprint *Sign rank, VC dimension and spectral gaps* explicitly identifies the projective-plane exponent gap: [PDF](https://www.ias.edu/sites/default/files/math/csdm/14-15/AlonMoYe2014.pdf).
- Guangjian Zhang, *Sharp Logarithmic-Product Bounds for List Replicability of Sign Matrices*, [arXiv:2611.10408v1](https://arxiv.org/abs/2611.10408), submitted November 7, 2026, Section 13.6, Theorem 13.9. Reports the projective-plane sign-rank interval with lower order √q and upper order q. The new prime-field result matches the lower order; no claim is made for all extension fields.
- Jürgen Forster, *A linear lower bound on the unbounded error probabilistic communication complexity*, JCSS 65(4), 612–625 (2002), [DOI](https://doi.org/10.1016/S0022-0000(02)00019-3).
- J. Forster et al., *Relations between communication complexity, linear arrangements and computational complexity*, FSTTCS 2001, LNCS 2245, 171–182, [DOI](https://doi.org/10.1007/3-540-45294-x_15). The generalized spectral bound applies to a real sign-equivalent matrix with minimum absolute entry greater than zero, not just a ±1 matrix.
- R. Paturi and J. Simon, *Probabilistic communication complexity*, JCSS 33(1), 106–123 (1986). Sign-rank characterization of private-coin unbounded-error communication.

## Proof and priority status

The recent rank-one-block result is the inspiration. The new paper supplies its own higher-rank gluing proof and the sharpness, weighted, prime-field modular, extension-field and finite-field-predicate derivations. The classical spectral bound and communication characterization are standard imported theorems. No conjectural matrix-multiplication exponent, SAT breakthrough, or other unrelated catalog result is necessary. The finite-field incidence result addresses a documented gap for prime-order projective planes and for odd-dimensional projective spaces. Independent expert review and exhaustive priority search are not supplied. The proof does not cover all finite planes, all prime powers in even dimension, bounded-error communication, or bounded-margin sign representations.
