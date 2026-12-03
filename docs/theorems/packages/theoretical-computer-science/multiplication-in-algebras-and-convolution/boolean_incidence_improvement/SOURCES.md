# Provenance and scope

Retrieved via the GitHub connector on 2 December 2026. Blob IDs identify the
versions retrieved; main-branch links may later change.

## Principal sources

1. [Faster multiplication in incidence algebras of product posets](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/incidence_complexity/paper.tex), blob `4b95fa2cedcc91faa9157addd625a214570a4a48`. Theorem (Boolean lattice), Input R, two-decomposition spectral envelope, monotone lower bound. This is the result strengthened.
2. [The exact asymptotic sum formula for matrix multiplication](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/asymptotic_sum_formula/paper/paper.tex), blob `7fab5eef0c437e5b5d4e0fdb051f63b4f440f40c`. The simultaneous wire-price hull used in Input R. No ordinary-sum rank additivity is assumed.
3. [Family 379: Euclidean tensor geometry and its applications to complexity and combinatorics](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its), including [Lean coverage](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/lean.md), blob `c2802f8ff071abfd34153f02e615880af1e6e360`. The source catalogue explicitly records the exact rectangular exponent, with [upstream comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixExponent.lean#L121-L131) and [proof](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean) at its pinned snapshot. No independent proof rebuild was performed.
4. V. Strassen, The asymptotic spectrum of tensors, J. Reine Angew. Math. 384 (1988), 102–152. Classical spectral characterization of asymptotic rank.

## Survey scope

Both the [main index](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems) and the [web index](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web) were opened. The main README and selected package READMEs were read: incidence complexity, path algebra complexity, dynamic pseudoinverse, bounded arboricity, prime patterns, and online matrix latency. The OpenAI and Anthropic computer-science indexes in the web tree and section titles of the Hexagon complexity LaTeX catalog were read. The web catalog lists upstream snapshots of OpenAI (`3344da59991ed94f9ba711217b29c1d760badfa6`), Anthropic (`487d55985d80f85f6b749248c513ec43eae38336`), and AxiomMath (`c578e9b1b80b7d649bde82eb8f0ff02d176ae301`). Only the indicated rectangular exponent and spectral hull are used as recent mathematical premises. This was a targeted selection, not a complete read of all theorem packages or manuscripts.

## External context and novelty

A targeted web literature search on asymptotic rank of Boolean-lattice incidence algebra multiplication and triangular-algebra tensors located J. Alman and B. Li, [Asymptotic Rank Speedup Theorems, Revisited](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.36/LIPIcs.CCC.2026.36.html), CCC 2026, a general framework for asymptotic-rank bounds. It is relevant background, not a premise. The search was not exhaustive and does not establish publication priority. The direct comparison with the identified ProveIt theorem is rigorous under the shared premises. The new proof is computer-assisted at the finite interval-certificate stage, not Lean-formalized. No edits to GitHub were requested or performed.
