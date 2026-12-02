# Sources and dependency audit

Retrieved on December 1, 2026 through the GitHub connector; public literature searches were also performed. The source results are treated as correct by stipulation, not independently certified. The repository catalog inspection was targeted; it was not an exhaustive review of all proofs in the 16.8 MB web statement catalog or the package collection.

## Essential inputs from OpenAI/math

[Euclidean geometry in the asymptotic spectrum of tensors, November 24, 2026](https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026).

Files read in the `build/` directory (Git blob SHAs):

| File | SHA | Use |
|---|---|---|
| `intro.tex` | `badaa033ae1b8c48848922d57a6ac5d4e6aaebac` | Theorem 1.1 (`thm:main`), Euclidean prices, wire prices and normalized mean width |
| `curvature.tex` | `9269654e26f361ff7b130ae3adcc8007db719a04` | Theorem 4.1 (`thm:crossing`), shifted two-wire crossing |
| `hilbert.tex` | `0eb6c62cecf2c2efd56adab4b84eb10b47a493ee` | Context: sharp common crossing exponent for two wires |
| `prices.tex` | `408773173318cb2dc09b5d288d021c969b7fed76` | Ordinary sum bound and fixed-placement closure (`lem:spectral-closure`) |

The imported crossing theorem only guarantees particular sequences of dimensions and strict shifts. The paper's padding lemma derives the arbitrary-dimension asymptotic version; endpoint shifts are handled by budget limits, not by invoking a stronger version of the input. No matrix-multiplication exponent theorem is used.

## ProveIt catalog

- [Main theorem directory](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems) and [README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md), blob `5adde6aaa55d6ae7cf967aa9f9a114ace4a0f7b0`; package list was scanned for related results.
- [Web theorem catalog](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web), README blob `985b403abcdc6749a166aefe6a974b19fb85d911`, vendor and family indices inspected. The catalog records the OpenAI source snapshot at `3344da59991ed94f9ba711217b29c1d760badfa6`.
- [Family 379: Euclidean tensor geometry](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its), especially [379.1](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.1-euclidean-geometry-in-the-asymptotic.md), read for the source theorem statements.
- [Cubical tensor conversion](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/cubical_tensor_conversion) README and paper source (paper blob `86297624e155fec514de97fcc14d44450ac029f9`), inspected for overlap; it concerns switched individual edge-wire resources and asymptotic local conversion, not restricted transversal rank decompositions.
- [Tensor spectrum conversion gap](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/tensor_spectrum_conversion_gap) README and paper source (paper blob `4fa923a12219e3c96ad3ae2eeb9134067c38b5b1`), inspected for overlap; it concerns matching tensors, noncrossing spectral tests and tripartite coarsenings.
- [Asymptotic sum formula](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/asymptotic_sum_formula), README inspected; it concerns matrix multiplication spectral hull and direct sums, not this restricted cut problem.

## External prior work checked

- S. Sra, [Euclidean Tensor Prices and Sharp Multiquadratic Composition Bounds](https://hexagonmath.org/2611.01066v1), November 25, 2026. Its abstract states the unrestricted root-sum-square partial-transpose exponent, and the paper describes orthogonal Euclidean lower witnesses and recursive crossing upper bounds. This unrestricted law is prior work, not a claimed new result here.
- S. Pokutta, [Exact-energy crossing decompositions and balanced fusion](https://lemmata.iol.berlin/energy-shell-crossings), November 27, 2026. Exact-energy refinement and balanced fusion across all transversal cuts. This paper does not claim priority for the general technique of composing crossings.
- K. Khoruzhii, [Crossing Decomposition for Subquadratic Noncommutative Circuits](https://lemmata.iol.berlin/crossing-decomposition), November 2026. Related two-wire construction, as cited by the OpenAI source.
- B. Rossman and D. Zhu, [Multi-Quadratic Sum-Of-Squares Lower Bounds Imply VNC^1 != VNP](https://doi.org/10.4230/LIPIcs.ITCS.2026.113), ITCS 2026. Partial-transpose rank framework.

Targeted queries for restricted transversal cuts, rank profiles, and forbidden cuts did not identify the specific three-cut exponent or unequal-budget arc proved here. This is not an exhaustive priority search, and the claims are proposed research contributions, not independently refereed breakthroughs.

## Dependency map

- Finite Euclidean rank-budget certificate: EP, elementary matrix rank and Gaussian moment estimate, closure argument.
- Padded crossing and fusion: SC, elementary matrix factorization and coordinate restriction.
- Cut transfer: elementary finite matrix rank inequality, independent of EP and SC.
- Two-cut characterization: certificate for lower bounds, shifted crossing for upper bounds.
- Three-cut arc and equal common exponent: explicit planar Gram witness for lower bounds, shifted crossing with a low-budget forbidden branch followed by cut transfer for upper bounds.
- Sparse fused families: both earlier ingredients, direct-sum geometry of orthogonal blocks, elementary sign counting.
