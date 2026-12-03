# Source and novelty audit

Accessed December 3, 2026 through the GitHub connector. The following paths are relative to [ProveIt](https://github.com/VladimirReshetnikov/ProveIt), branch `main`, unless stated otherwise. Hashes identify the returned Git blob contents, not a guarantee that `main` is immutable. Directory listings of `docs/theorems`, `docs/theorems/web` and `docs/design` were inspected, as were the relevant CS headings of `docs/theorems/README.md`. This is a targeted investigation of the most relevant entries, not a line-by-line audit of the 16.8 MB web catalog or every theorem package.

## Imported theorem

- [`docs/theorems/web/README.md`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md) — `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`.
- [`docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/README.md`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/README.md) — `72880a51f6123ded2b31dc7c9f5ce474ef269673`.
- [`docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/anthropic/theoretical-computer-science/fine-grained-algorithms/statements.md) — `d7324932a038d53bf3eb03702dede6b15c693127`. AF-F14 (Corollary 26): deterministic exact thin-product entry oracle with O(N²/D^0.063) preprocessing and space and O(D^0.437) query, N >= D^18. AF-F12 (Theorem 24): general tradeoff used separately in the paper. Original source as catalogued: Josh Alman and Virginia Vassilevska Williams, *Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs*, [arXiv:2610.06783v1](https://arxiv.org/abs/2610.06783v1). The catalog links the [pinned upstream Lean statements](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/3sum-apsp/PaperStatements.lean). The catalogued theorem is assumed, not independently validated, and the Lean code was not checked.
- `docs/theorems/web/openai/README.md` — `e84ae7fcba24a0c52f416bd52dd1fcea0909170d`.
- `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/README.md` — `92b6cf9ab0e5bd915d630024d9efd9eb649a71a1`.
- Same family, `379.5-the-logarithmic-exponent-of-integer.md` — `5b08744ec350b58e30d3369dad01b2791b3aa34d`. An optional stronger integer multiplier; not needed for the bounds.
- Same family, `379.6-the-matrix-multiplication-exponent-is.md` — `03bd503e376165221cec01f6d41f6672a0232268`. Inspected selected material but not used as a dependency.

## Existing design boundary

- [`docs/design/README.md`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/design/README.md) — `f9f4fe42f5c1f71c73271ee692892917842a742d`. Lists eight design packages (matrix inversion, pseudoinverses, product quantiles, persistent Gram queries, hot-endpoint snapshots, SAT counting).
- `docs/design/landmark_gram_index/README.md` — `65bd32b5a3a75cae599fddf2e723ea03316f968f`; selected portions of `paper.tex` — `9b5d428bfd190f57b73e472debf70fa686d8235c`.
- `docs/design/hot_endpoint_compressed_snapshots_2026-12-03/README.md` — `cb7e45b1e3db103a0c96013a6191a41dff22df99`.
- `docs/design/quantile_product_research/README.md` — `63e702414a02068ca3fccb5585ed6c30cd7db383`.
- `docs/design/weighted_range_quantile_research/README.md` — `b5ca9e2bb349d459aa732632892af0cf6c16d27e`.
- Relevant neighboring theorem packages, under `docs/theorems/packages/theoretical-computer-science/fast-matrix-algorithms/`, README files inspected: `persistent_triangle_research` — `f9b81f6e26129ded9a8ae2f5733096378aa72842`; `matrix_sketch_rank_2026-12-03` — `42e40f89467e97b69a651ee971fe0c8f84606ab0`; `four_cycle_research` — `140d7c96775a005bf7fc74e8a8a7742a63debd55`; `tree_path_complexity` — `e5a8e07a32a2f60c37a74a3862cf5c76ee63b26a`; `folded_rank_correction` — `8a76fe627a0cd5cb12a08e40a152e06fcdbe4925`. These were considered for candidate selection, not used in the final proof.
- [Durable7 README](https://github.com/VladimirReshetnikov/Durable7) — `a8e25464f331843ffff78c4a2b03df86ef592d43`, default branch. Relevant analogies: rank/select, compact deltas, immutable snapshots; LagRange does not provide full persistence.

## External comparisons and classical tool

- Bille et al., *Gapped String Indexing in Subquadratic Space and Sublinear Query Time*, [STACS 2024, DOI](https://doi.org/10.4230/LIPIcs.STACS.2024.16). Theorem 6, general gapped set-intersection reporting; verified against the published PDF. The comparison specializes its displayed general bound to the short, dense universe and a matched small-output query exponent. It is not a lower bound or an exhaustive best-known bound for that restricted universe.
- Harvey and van der Hoeven, *Integer multiplication in time O(n log n)*, [Annals of Mathematics, 2021](https://doi.org/10.4007/annals.2021.193.2.4). Classical deterministic exact near-linear multiplication for the bridge cost.
- Kopelowitz, Pettie and Porat, [*Dynamic Set Intersection*](https://web.eecs.umich.edu/~pettie/papers/DynamicSetIntersection.pdf), WADS 2015. Related ordinary-intersection work; inspected bibliographic information and abstract, not used for a dominance claim.

## Novelty limits

The proposed dynamic lag-distribution and source-masked pair-reporting compiler combines known and catalogued ideas. The paper identifies the new interface, all-lag bridge construction, signed prefix corrections, orientation and mask-accounting tradeoffs. Neither a worldwide priority claim nor a proof of optimality is made. No repository writes were requested or performed.
