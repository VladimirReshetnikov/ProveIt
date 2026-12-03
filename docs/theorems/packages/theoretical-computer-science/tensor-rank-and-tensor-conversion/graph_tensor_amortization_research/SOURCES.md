# Source and novelty audit

Inspected via the GitHub connector on December 3, 2026. Paths are relative to https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems unless noted. Blob hashes identify the exact fetched textual versions; no claim is made that the moving `main` branch is immutable.

| Source | Blob SHA / scope | Use |
|---|---|---|
| `README.md` | `9262836e52c706bd959515b942f8ee5b40c441bd` | Package index, title screening, catalog structure. |
| `RESULTS.md` | `c062880da6e78d6036a9350419e2f96db8e3dc74` | Retrieved opening excerpt; not read in full. |
| `web/README.md` | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | Web catalog structure and source snapshot. |
| `web/ATTRIBUTION.md` | `03db4d723ad96519330bb95f093d2dfd1a9f3157` | Upstream attribution. |
| `web/openai/README.md` | filtered family index | Candidate selection. |
| `web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/README.md` | family 379 index | Spectral geometry and matrix multiplication context. |
| `web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.1-euclidean-geometry-in-the-asymptotic.md` | `f6a58c284d1bd7de5a938ce2659547c8286bfc15` | Euclidean prices, wire metric, compatible spectral point context. Read relevant opening statements. Not needed as an additional assumption. |
| `web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.6-the-matrix-multiplication-exponent-is.md` | opening excerpt | Considered; exact matrix exponent is not needed in the new proof. |
| `packages/theoretical-computer-science/tensor-rank-and-tensor-conversion/multipartite_tensor_rank_research/paper.tex` | `6fa3fd0de9de5f3d4a25e82730e15c0538e8620c` | **Principal input:** quadratic mass lemma and graph tensor spectral formula; prior linear amortization. Read the introductory and mass-lemma sections and package README. |
| `packages/theoretical-computer-science/tensor-rank-and-tensor-conversion/graph_tensor_rigidity/paper.tex` | `5aef677d79f6ff18bceb3821a0062c71fcb925b0` | Corroborating mass inequality and spectral representation, near-bipartite graph results. Read introduction, input and concluding sections. |
| `packages/theoretical-computer-science/tensor-rank-and-tensor-conversion/heterogeneous_matrix_batches/README.md` | `a389b857c5a855a738e42741b8460313b2b8a1b1` | Related logarithmic amortization result, different setting. |
| `packages/theoretical-computer-science/tensor-rank-and-tensor-conversion/universal_tensor_sources/README.md` | `82d30d7eb923081f244563dd0cc55cfeb40675a7` | Related matching library for coarsened conversion; distinct objective. |

Also inspected README or source excerpts of the circumradius law, three-cluster principle, tree tensor activation, tensor real-algebraic completeness, permuted tensor rank, and matrix sketch packages while choosing a problem. The entire 377-package collection and all 730 upstream manuscripts were **not** read individually.

## External verification / comparison

- H. Zhou, *Asymptotic Spectral Geometry and the Complexity of Tensors* (Nov. 28, 2026), https://arxiv.org/abs/2611.38525. The public abstract states the all-field complete-graph equality. The ProveIt mass-law package imports it; we accept the inequality rather than verify its proof. The earlier version https://arxiv.org/abs/2610.34273 has a complex-field statement in its abstract; we use the all-field premise of the catalog, not that earlier abstract alone.
- Z. Wang et al., *Three-Block Bounds for the Asymptotic Rank of Weighted Graph Tensors* (Nov. 27, 2026), https://arxiv.org/abs/2611.37796. Related mass and graph-rank geometry, not library-size minimization.
- *Asymptotic Rank Speedup Theorems, Revisited*, https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.36/LIPIcs.CCC.2026.36.html. General spectral speedup framework, consistent with our use of a maximum of sums.
- Classical: Strassen, *The asymptotic spectrum of tensors*, J. Reine Angew. Math. 384 (1988), 102–152; weighted matrix-tree theorem; elementary symmetric mean inequalities. Rooted forest identity proved in the new paper.

Targeted web searches used combinations of `asymptotic tensor rank`, `direct sum`, `graph tensors`, `perfect matchings`, `spanning trees`, `library`, `amortization`, and `hafnian`. Relevant work was found, but no matching library-size transition was identified in the inspected titles, abstracts or catalogued sources. This is not an exhaustive bibliographic or historical priority search. The novel candidate is the sharp exponential library tradeoff and the finite partition-function bounds, not the mass inequality or Strassen's framework.
