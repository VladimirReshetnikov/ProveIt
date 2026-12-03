# Sources and dependency manifest

Retrieved through the GitHub connector on 2026-12-02, branch `main`. Blob identifiers are those returned by the connector. Repository URL: https://github.com/VladimirReshetnikov/ProveIt

| Source path | Git blob SHA | Use |
|---|---|---|
| `docs/theorems/README.md` | `ebc6898025d9c5460a606c5aac0a3a775f322c18` | Package overview and nearby titles |
| `docs/theorems/RESULTS.md` | `2f6418ef8163ba5e1679190cb546e1668a9350a6` | Consulted opening theorem statements; not a full 2,348-statement review |
| `docs/theorems/web/README.md` | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | Web catalog layout and imported snapshots |
| `docs/theorems/web/hexagon_complexity_catalog.tex` | `ae5b0eff3dfa8c66ec0da52249b22a640444242e` | Reviewed overview and relevant complexity entries |
| `docs/theorems/packages/theoretical-computer-science/rank_two_annealed_determinant/paper.tex` | `ffe7dd85a146957c71eee3849f6c72aa44a33bac` | Baseline and open direction 3: fixed coupling and finite alphabet |
| `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.3-circuit-lower-bounds-for-hamiltonian.md` | `a96dc83692307ec16a3f01b75e42f55440d3d06b` | `thm:main` and `cor:sparse-support`, conditional arithmetic lower bound |
| `docs/theorems/web/anthropic/theoretical-computer-science/k-cnf-counting-and-eth/statements.md` | `5c346ed84c9aad974741786ddb47d6bb79bf68f1` | AF-E01, conditional exact counting upper bound |

The main theorem and precision law depend only on elementary proofs and the classical #P-hardness of the binary permanent. The imported web results are assumed only for the separate arithmetic and time bounds. The web entries were read as Markdown/LaTeX sources, not as PDFs.

## External references

- L. G. Valiant, *The complexity of computing the permanent*, TCS 8 (1979), 189–201, https://doi.org/10.1016/0304-3975(79)90044-6. The #P-completeness claim is under polynomial-time counting Turing reductions.
- OpenAI, *Almost-Linear-Time Maximum-Cardinality Matching in Sparse General Graphs*, September 24, 2026, https://github.com/openai/math/blob/main/preprints/Almost-Linear-Time-Maximum-Cardinality-Matching-in-Sparse-General-Graphs-September-24-2026/build/sections/09-uniformization.tex. The alternating-port gadget occurs there; it is reproved here, and not claimed novel.
- M. Bayati et al., *Simple deterministic approximation algorithms for counting matchings*, STOC 2007, 122–127. Background, not a proof dependency.
- OpenAI sparse support statement permalink: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/comparison.tex#L298-L307
- Anthropic counting statement permalink: https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/eth/MainResults.lean

## Scope of review

The theorem directory and `web` subdirectory were both inspected; this was a targeted rather than exhaustive review of all packages or publications. The new conjunction of constant coupling, single-query radix recovery, arbitrarily large polynomial girth, and a high-precision easy/hard separation is proved relative to the selected baseline. No claim is made that matching polynomial hardness at fixed activity, series substitution, or the degree-three gadget is itself historically new. No formal proof checker was run on upstream theorems or on the new argument.
