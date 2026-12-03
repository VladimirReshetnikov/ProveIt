# Source review and dependency ledger

Reviewed December 3, 2026 via the GitHub connector. These SHA values identify file blobs rather than commits. The review was targeted to relevant CS results, not every theorem in the catalog.

## ProveIt (https://github.com/VladimirReshetnikov/ProveIt)

| Path | Blob SHA / role |
|---|---|
| docs/theorems/README.md | f899b9363c19f6536bd95c0d1d66e40dbb6a55f9 |
| docs/theorems/RESULTS.md | 93245ab1f3ff874b7379cdb8678769509ffd2299 |
| docs/theorems/web/README.md | 7c6887e3d6f9ab18c41c51a935a7d66ac425dd01 |
| docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md | AF-F14, load-bearing theorem; AF-F12, generalization |
| docs/theorems/web/openai/theoretical-computer-science/README.md | 40b5c60b1e36e1288be84d5cc0bc0a0b2b353067 |
| docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/README.md | 92b6cf9ab0e5bd915d630024d9efd9eb649a71a1 |
| docs/theorems/web/hexagon_complexity_catalog.tex | ae5b0eff3dfa8c66ec0da52249b22a640444242e |
| docs/theorems/packages/theoretical-computer-science/fast-matrix-algorithms/persistent_triangle_research/paper.tex | 1692636e81854ec0bdc317f1c8acbf4ff18827d6 |
| docs/theorems/packages/theoretical-computer-science/fast-matrix-algorithms/weighted_range_quantile_research/manuscript.tex | 40f52db505128936f0c49c9b7a0a5ee925793f22 |

The web catalog pins Anthropic to upstream commit `487d55985d80f85f6b749248c513ec43eae38336` and OpenAI to `3344da59991ed94f9ba711217b29c1d760badfa6`.

## Durable7 (https://github.com/VladimirReshetnikov/Durable7)

| Path | Blob SHA |
|---|---|
| README.md | a8e25464f331843ffff78c4a2b03df86ef592d43 |
| docs/reference/data-structure-catalog.md | 722fa3500e69f793480a4fc5226ca3a2f52b6a11 |
| src/CSharp/docs/FingerTree/range-update-sequence.md | 42174e8e8071943c22c05969d0d4097107b |
| docs/proposals/persistent-run-delta-vector-2026-07-29.md | af121d80f3432e6e53004e7b21c0701d9fd4363f |
| docs/proposals/contextual-rank-sequence-2026-07-25.md | 55220a73e840bffd9de21289b8291d5318ded809 |

## External literature checked

- Alman and Vassilevska Williams, arXiv:2610.06783v1, https://arxiv.org/html/2610.06783v1 — Theorem 24, Corollary 26, Theorem 30. AF-F14 is Corollary 26.
- Driscoll et al., Making Data Structures Persistent, JCSS 38 (1989), https://doi.org/10.1016/0022-0000(89)90034-2.
- Fiat and Kaplan, Making Data Structures Confluently Persistent, Journal of Algorithms 48 (2003), https://doi.org/10.1016/S0196-6774(03)00044-0.

## Dependencies

AF-F14 -> Lemma 3.1 -> Theorem 5.2, Theorem 5.4, Theorem 6.1. AF-F12 -> optional generalization in Proposition 7.1. Path copying and elementary ring identities establish the structural operations and correctness independently of the fast backend. OpenAI family 379 and Hexagon material were surveyed but not needed for the final proof. No independent proof-checker certification or exhaustive priority search is claimed.
