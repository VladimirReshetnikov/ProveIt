# Source audit and dependency boundary

Inspected through GitHub on December 2, 2026. The directory listings and catalog files were read on `main`; the upstream OpenAI declarations are pinned to the snapshot named by the web catalog. No repository writes were performed.

## ProveIt catalog

- [Main directory](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems), including the package README (blob `0ef41b14351c2ae0b3bdfb96d35c5c0043926dd2`).
- [Web catalog](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web), README blob `985b403abcdc6749a166aefe6a974b19fb85d911`.
- [OpenAI theoretical computer science index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/README.md), blob `40b5c60b1e36e1288be84d5cc0bc0a0b2b353067`.
- [OpenAI family 379 index and Lean scope](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its).
- Also surveyed the Anthropic fine-grained algorithms and k-CNF counting statements, the OpenAI 107, 109, 103, 114, 115, 120, 130, 138 and 380 index entries, and the two OpenAI 130 Fourier manuscripts. These were considered but are not premises of the main results.
- Related packages inspected for overlap: [block tensor network exponents](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/proveit_complexity_dec02), [binary kernel complexity](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/binary_kernel_complexity), [subset transform complexity](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/subset_transform_complexity). These have different target problems.
- A targeted repository code search for `group convolution`, `Plancherel`, `extraspecial`, and `group algebra` did not identify an equivalent phase theorem. Search coverage is not exhaustive.

## Essential nonclassical input

Upstream commit `3344da59991ed94f9ba711217b29c1d760badfa6`:

- [Comparator: MatrixExponent.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixExponent.lean#L121-L131), blob `3dad39587df3a08b3904bf258eae27b863553e4b`. Inspected lines 1–131, including the arithmetic model, formal correctness, and exponent definition. The comparator statement is a challenge interface containing placeholders.
- [Implementation: ExactExponent.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean), blob `c0a1bc6519c86e87e9672b3cdf7b8e766acd3a37`. Inspected the actual theorem `OAI.LinearAlgebra.SpectralBooks.rectangular_exponent` and its immediate proof term. Its transitive imports were not audited; no upstream Lean build was performed.

For sorted nonnegative weights x>=y>=z, the claimed exact exponent is

`x + y + max(0,(x+y)*z-x*y)^2/(4*x*y*z)`

with the correction zero on coordinate planes. This includes the square exponent 9/4. This exact equality, not just the upper bound, is the sole nonclassical assumption used in the new proof.

## Classical tools and related literature

- V. Strassen, *The asymptotic spectrum of tensors*, J. Reine Angew. Math. 384 (1988), 102–152. Spectral duality is used to obtain the rank lower bound for arbitrary batches of identical blocks. It does **not** require ordinary tensor rank to be additive on heterogeneous sums.
- A. Wigderson and J. Zuiddam, *Asymptotic spectra: Theory, applications, and extensions*, Bull. AMS 63 (2026), 199–331, [DOI](https://doi.org/10.1090/bull/1880).
- *Asymptotic Rank Speedup Theorems, Revisited*, CCC 2026, [Theorem 6](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.36/LIPIcs.CCC.2026.36.html), explicit spectral-duality formulation.
- H. Cohn, R. Kleinberg, B. Szegedy and C. Umans, *Group-theoretic algorithms for matrix multiplication* (2005), [paper](https://kam.mff.cuni.cz/~matousek/cla/cohn-al-matmult-new.pdf), especially the character-degree moment in Theorem 1.8. This establishes important prior context for the scalar formula; it is not presented here as a novel general identity.

The report uses standard Wedderburn decomposition, elementary character theory, Stirling estimates, relative entropy, and reverse differentiation. The entropy law has an unconditional version with the true (possibly unknown) rectangular exponent in place of the catalogued formula. The numerical exponents, explicit threshold formula, and the extraspecial phase transition require the exact accepted input.

No claim of a verified literature-wide priority search or of an independently validated upstream breakthrough is made. The report is a proposed new mathematical deduction conditional on the requested assumption.
