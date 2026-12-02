# Source audit

Accessed via GitHub on December 1, 2026. Source locations are given so that the imported theorem and the scope can be checked.

## Main upstream input

- [OpenAI manuscript directory](https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026)
- [Introduction / Theorem 1.1, LaTeX](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex), retrieved blob SHA `badaa033ae1b8c48848922d57a6ac5d4e6aaebac`.
- [Calculus of prices / Lemma 2.1, LaTeX](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/prices.tex), directory-listed blob SHA `408773173318cb2dc09b5d288d021c969b7fed76`.
- [Manuscript README](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/README.md), blob SHA `be4db1541e858fefe0545a95d303a6dbf0e10ec0`.

Use the stated existence of compatible spectral points over every field, exact wire and shared-label price, additivity under block direct sum, multiplicativity, and restriction monotonicity. The border result is given a short proof in the manuscript as well. No assumptions about numerical accuracy or LOCC transformations are imported. Only finite Euclidean dimensions are used. Source LaTeX was read, rather than relying on PDF extraction.

## ProveIt

- [Theorem package index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md), blob SHA `b9b3283fbd1545b3de0c9d2c344f770c455ee0eb`.
- [Web catalog](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md), blob SHA `985b403abcdc6749a166aefe6a974b19fb85d911`.
- [OpenAI web index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/README.md), screened for tensor, geometry and spectrum entries.
- [Family 379](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its): read the synopsis (blob `92b6cf9ab0e5bd915d630024d9efd9eb649a71a1`), the Euclidean geometry statement catalog (blob `f6a58c284d1bd7de5a938ce2659547c8286bfc15`), and Lean scope notes (blob `c2802f8ff071abfd34153f02e615880af1e6e360`). The catalog pins the upstream OpenAI snapshot to commit `3344da59991ed94f9ba711217b29c1d760badfa6` and distinguishes the finite-dimensional formalization from the infinite-dimensional extension.

The package index listed 150 packages and the web catalog listed 375 OpenAI result families. The survey was targeted: these indexes and the relevant family were inspected, not all proofs, PDFs, or package artifacts. The main theorem is explicitly assumed correct as requested, not independently checked. No repository modifications were made.

## Related work / limited priority check

- Christandl, Vrana, Zuiddam, [Asymptotic tensor rank of graph tensors: beyond matrix multiplication](https://arxiv.org/abs/1609.07476).
- Cui, Freedman, Sattath, Stong, Minton, [Quantum Max-flow/Min-cut](https://arxiv.org/abs/1508.04644). Common-base integer capacities are a known case. The manuscript proves the particular case directly by path routing, then derives the exact sum over alternative graphs and entropy dual.
- Search queries included combinations of asymptotic spectrum, graph tensors, coarsening, partitions, localizable rank, and quantum max-flow/min-cut. These checks were limited and do not certify that no overlapping result exists, particularly in recent or unpublished work.

No independent peer review, comprehensive novelty search, or formal proof checker run was performed. The theoretical construction sizes may be very large; the verification code is finite and symbolic where necessary.
