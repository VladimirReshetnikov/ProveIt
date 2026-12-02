# Provenance and dependency audit

## ProveIt catalog inspected through the GitHub connector

- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems
- `README.md` blob `1d1dd3f43f3dd16e3708324c0b211eb3775eec6e`
- `RESULTS.md` blob `b3c725393fcb2b172f5dd81f78c7dd9abe3e23d1`
- `web/README.md` blob `985b403abcdc6749a166aefe6a974b19fb85d911`
- `web/openai` tree `a9cc48a7fdae57fd6048d8ced782ea10fc1170aa`, including the theoretical-computer-science subtree
- Principal entry: [`379.4-the-logarithmic-exponent-of-finite.md`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.4-the-logarithmic-exponent-of-finite.md), blob `fc13d1e4f44df4700e55339fa6f79122024ff9f9`.
- Also considered the ETH counting entry 378.1, circuit lower-bound entry 379.3, matrix multiplication entry 379.6, and prior Fourier entry 130.1; the final proof does not require those results. Top-level weighted-counting, rank-interaction, and circuit-lower-bound packages were examined to help choose a distinct direction.

The catalog web README pins OpenAI/math at commit `3344da59991ed94f9ba711217b29c1d760badfa6`. The source is the November 24, 2026 preprint [The logarithmic exponent of finite Fourier transforms](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026). The geometry and quotient source text was fetched in addition to the catalog statements. The authorship of the imported results remains with their source; this packet gives restatements and derivations, not a replacement for that paper.

## Imported dependencies

| Source location (under the preprint's `build/`) | Exact labels | Use |
|---|---|---|
| `geometry.tex` | `geo:spectrum`, `geo:copy`, `geo:saturation`, `geo:first-phase` | Compatible spectral plane, sublevels, rectangle bound, and saturation from weighted swap in the two-phase border |
| `quotient.tex` | `bch:quotient-test`, `bch:time-expansion` | Transfer projected list values into size lower bounds even for feedback and globally mixed errors |
| `grids.tex` | `up:grid`, `up:fourier` | Linear circuit upper bound for tensor products of invertible triangular Toeplitz matrices |
| `packing.tex` | `thm:conv` | Division-free formal polynomial multiplication upper bound |

The paper restates the relevant assumptions. In particular, the price saturation statement for an ordinary split Fourier transform cannot simply be applied to the binary group in characteristic two. The characteristic-two witness is constructed by two algebraic degenerations and then the general `geo:first-phase` proposition is applied, which has no invertibility-of-order hypothesis. The dual-list Gram test removes the requirement of orthogonality. The two-use transfer and four-use reduction then imply the main result.

## Related work checked

- Björklund, Husfeldt, Kaski, Koivisto, [Fourier meets Möbius: fast subset convolution](https://arxiv.org/abs/cs/0611101), 2006/2007 (ranked zeta convolution, O(2^d d^2) field/ring operations).
- Perles and Weinstein, [A Fast Algorithm for Subspace Convolution](https://arxiv.org/abs/2611.13134), November 9, 2026 (Boolean zeta baseline and subspace-lattice results in different models).
- Alman and Li, [Kronecker Powers, Orthogonal Vectors, and the Asymptotic Spectrum](https://arxiv.org/abs/2509.14489), September 2025 (depth-two linear circuits, distinct model).

Targeted text searches in the ProveIt inventory and web searches for binary Kronecker-transform circuit complexity, Boolean zeta lower bounds and subset convolution did not reveal the exact mixed-axis, rank-robust theorem derived here. This is a limited check, not a comprehensive literature review or a guarantee of priority. The theorem depends on the assumed catalog results and has not been independently checked by a proof assistant.
