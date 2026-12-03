# Source review and provenance

Review date: 2026-12-03. All paths under ProveIt are relative to `main` at the time of inspection. Git blob IDs are included for identification; they are not assertions of a single atomic commit snapshot. The source survey was targeted at CS and persistent data structures, not a line-by-line review of every theorem or archive.

## ProveIt catalogs

Repository: https://github.com/VladimirReshetnikov/ProveIt

| Inspected source | Git blob SHA |
|---|---|
| `docs/theorems/README.md` | `3fc49f68cb0b21a621c63723ffae29fcd0d97249` |
| `docs/theorems/RESULTS.md` | `17af71c22f03f09803cec72dd2a700befc6b1423` |
| `docs/theorems/web/README.md` | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` |
| `docs/design/README.md` | `3df24a446d37edc88a0b3fe284999be1fd40032e` |
| `docs/design/branchrank_research.zip` | `858e7c003231d829ffffe9cbfbec87ebedcbf74a` |
| `docs/design/matrix-inverses/branchwood_persistent_matrix_inverse/paper.tex` | `241d0c4ac9a9879bc7b0ddd64129b30b1e70af32` |
| `docs/design/matrix-inverses/BranchInverse_research/paper.tex` | `a3e35652d8ad94f0f45610b01677b7b98cf0697d` |
| `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/lean.md` | `c2802f8ff071abfd34153f02e615880af1e6e360` |

The theorem and results catalogs were screened for relevant CS entries. The web catalog was inspected, including Anthropic's fine-grained algorithm results and OpenAI's family 379 (square/rectangular multiplication). The design catalog and relevant papers were reviewed for overlaps with inverse maintenance, convolution, Gram queries, range mode, and rank queries. The BranchRank ZIP was fetched via GitHub; its README and the beginning of its manuscript, including its principal theorems, were decoded and read. A subsequent attempt to fetch more of that archive returned 404, so its deeper sections were not inspected. Other design archives were not all read in full. RankLens uses BranchRank's explicit pair-query bound as its comparator; it does not claim that BranchRank has no possible sensitivity optimization.

The primary imported arithmetic law is the rectangular upper bound referenced by the family 379 Lean catalog. Direct upstream references listed in that catalog:

- https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixExponent.lean#L121-L131
- https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean

These are accepted inputs as requested. The manuscript does not infer rectangular exponents from the square exponent alone, nor claim to have checked the formalization.

## Durable7

Repository: https://github.com/VladimirReshetnikov/Durable7

`README.md`, blob `a8e25464f331843ffff78c4a2b03df86ef592d43`. Used for the immutable/persistent-collection design context. RankLens is a separate research prototype; no integration or API parity with Durable7 is claimed.

## External literature

See the paper bibliography for the full list. In particular:

- Dynamic matrix rank (Frandsen and Frandsen, 2009): https://doi.org/10.1016/j.tcs.2009.06.012
- Dynamic matrix inverse: improved algorithms and matching conditional lower bounds (van den Brand, Nanongkai and Saranurak, 2019): https://arxiv.org/abs/1905.05067
- Dynamic Rank, Basis, and Matching (van den Brand, Kumar and Zhang, ICALP 2026): https://doi.org/10.4230/LIPIcs.ICALP.2026.45 ; https://arxiv.org/abs/2605.09917

The recent rank-sensitive dynamic literature was consulted to distinguish a cap-sensitive conditional upper bound from actual-rank results, and to avoid a blanket novelty claim about dynamic rank or randomized elimination. The claimed new contribution is the particular persistent sensitivity/readout construction and its proved upper bounds.
