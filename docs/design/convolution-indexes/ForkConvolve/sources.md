# Source and dependency ledger

Accessed 3 December 2026 through the GitHub connector; entries below are blob SHAs returned by the connector, not asserted commit hashes. The repository is VladimirReshetnikov/ProveIt unless otherwise noted. All links are relative to https://github.com/VladimirReshetnikov/ProveIt/blob/main/.

| Path | Blob SHA | Role |
|---|---|---|
| `docs/theorems/README.md` | `8f97559f0314870b921d8ca037f06c758cb2fdda` | CS package inventory; identify convolution packages |
| `docs/theorems/web/README.md` | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | Web catalog and upstream snapshot |
| `docs/theorems/web/openai/theoretical-computer-science/README.md` | `40b5c60b1e36e1288be84d5cc0bc0a0b2b353067` | CS families |
| `docs/theorems/web/anthropic/theoretical-computer-science/README.md` | `4b39cb1ef1806326b8ec8d324486c8da2443a9a1` | CS families |
| `docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md` | `d7324932a038d53bf3eb03702dede6b15c693127` | AF-F14 reviewed; not required by results |
| `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/README.md` | `92b6cf9ab0e5bd915d630024d9efd9eb649a71a1` | Source family index |
| `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.4-the-logarithmic-exponent-of-finite.md` | `fc13d1e4f44df4700e55339fa6f79122024ff9f9` | Fourier upper bound; accepted premise |
| `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md` | `03bd503e376165221cec01f6d41f6672a0232268` | Square MM upper bound; accepted premise |
| `docs/theorems/packages/theoretical-computer-science/multiplication-in-algebras-and-convolution/characteristic_convolution/README.md` | `8947e49a6d4d19dc6034a5ba45972dc8aeb6aeed` | Characteristic-sensitive static complexity; independent specialized proof supplied |
| `docs/theorems/packages/theoretical-computer-science/multiplication-in-algebras-and-convolution/nonabelian_convolution_complexity/README.md` | `5b5e98823624695f4f789b001a6734a40dc0de1a` | Context; not required as a premise |
| `docs/theorems/packages/theoretical-computer-science/multiplication-in-algebras-and-convolution/perfect_centerless_complexity_2026-12-02/README.md` | `eede0403c58f001953d225799f4dfa4f64bb49a9` | Context; not required as a premise |
| `docs/design/README.md` | `f9f4fe42f5c1f71c73271ee692892917842a742d` | Survey of existing designs |
| `docs/design/branchwood_persistent_matrix_inverse/README.md` | `e9d457ffb3d130a751de5b8ae2f47ab1c2a603e7` | Midpoint checkpoint precedent |
| `docs/design/landmark_gram_index/README.md` | `65bd32b5a3a75cae599fddf2e723ea03316f968f` | Landmark pair and residual-query precedent |

Durable7 `README.md`, blob `a8e25464f331843ffff78c4a2b03df86ef592d43`, reviewed via connector. No repository modifications were performed. The web index identifies the OpenAI upstream commit as `3344da59991ed94f9ba711217b29c1d760badfa6`.

## External literature screened

- Driscoll, Sarnak, Sleator, Tarjan, Making Data Structures Persistent (1989): https://doi.org/10.1016/0022-0000(89)90034-2
- Alman et al., More Asymmetry Yields Faster Matrix Multiplication (SODA 2025): https://doi.org/10.1137/1.9781611978322.63 (historical comparison to 2.371339, not latest pre-9/4 bound).
- Assadi and Shah, An Improved Fully Dynamic Algorithm for Counting 4-Cycles in General Graphs Using Fast Matrix Multiplication (2025): https://arxiv.org/abs/2504.10748 (Appendix A invalidates the candidate dense four-cycle direction; not a dependency).

## Scope and boundaries

The source screening was selective, not a complete review of the many packages. Only the 379.4 Fourier and 379.6 square-MM upper bounds are needed for the respective conditional improvements. The generic compiler, the extraspecial characteristic-two algorithm, and the scheduler proofs are independent of those claims. Neither upstream Lean code nor fast asymptotic circuits were replayed. The proposed contribution is the all-shifts ordered cross-version convolution index and its complexity and real-time paired variant, not midpoint marking or elementary bilinearity. Comparisons are with concrete previous static algorithms used in a reference rebuild scheme and standard persistent-vector scanning, not established dynamic lower bounds. Priority is not certified. The reference implementation is not a Durable7 port.
