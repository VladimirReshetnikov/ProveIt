# Source ledger (December 2, 2026)

The GitHub connector was used read-only to list both `docs/theorems` and `docs/theorems/web`, read the root and web indexes, the web complexity catalog, and relevant local package descriptions. These were fetched from `main`; the following observed Git blob IDs identify the key source versions. This is not a complete read of the 1.3 MB RESULTS.md or all 237 packages.

Repository: https://github.com/VladimirReshetnikov/ProveIt

| Inspected source | Blob ID | Use |
|---|---|---|
| [Root theorem index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md) | `123c68ad4a35b49324b9fd1e2d44631d88462370` | surveyed the theoretical computer science package table (99 packages) |
| [Web theorem index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md) | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | source and category layout |
| [Web complexity catalog](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/hexagon_complexity_catalog.tex) | `ae5b0eff3dfa8c66ec0da52249b22a640444242e` | C02 permanent lower bounds and C09 quantitative PIT/Exact Matching |
| [Local PIT paper README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/pit-from-permanent-hardness/README.md) | `22473a2c91c42e3c85af10e595d2a3d1b7b86173` | precise input and scope |
| [Local PIT paper](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/theoretical-computer-science/pit-from-permanent-hardness/paper/paper.tex) | `4ad90d673e438497d5cb800c3927ec47634685a2` | main theorems 1.1–1.2, exact integer hitting points, PIT consequences |

Additional inspected package descriptions, all in `docs/theorems/packages/theoretical-computer-science/`: `weighted_counting_transfer`, `projected_constraint_counting`, `determinant_partition_research`, `connectivity_complexity_breakthrough`, `sparse_lowrank_exact_research`, and `exact_connectivity_and_hidden_state_reconstruction_2026-12-02`. They help delimit adjacent counting/compilation contributions. The local determinant-partition paper concerns exact counting of common bases under sparse representation assumptions, not the support decision problem proved here. No full proof audit of these adjacent papers was performed.

## Imported theorem (accepted, not re-proved)

- Dave Goel, [Deterministic Exact Matching in Subexponential Time](https://hexagonmath.org/2611.01193v3), version 3, with quantitative PIT over integers and group-ring Pfaffian reduction. As also recorded in the local PIT paper, the two imported time bounds are exp(exp(O((log s)^(3/4)))) and exp(exp(O(sqrt(log s) log log s)). Here s bounds integer circuit encoding length, output degree, and output coefficient bit length. These rest on the recent catalogued characteristic-zero permanent lower bounds. The stronger bound is not claimed to have the same formal verification status as the weaker one.
- The standard division-free Pfaffian circuit construction is used over a commutative group ring; the source above explicitly uses this interface. No positive-characteristic derandomization is assumed.

## Related literature / novelty check

- Koana & Wahlström, [Faster Algorithms on Linear Delta-Matroids](https://doi.org/10.4230/LIPIcs.STACS.2025.62), STACS 2025. Contraction and projected representations, randomized weighted intersection and parity, Theorem 5.
- [Matching Problems with Delta-Matroid Constraints](https://doi.org/10.1137/110860070), SIAM J. Discrete Math., 2014. Prior delta-matroid matching.
- Kazda, Kolmogorov, Rolínek, [Even Delta-Matroids and the Complexity of Planar Boolean CSPs](https://doi.org/10.1137/1.9781611974782.20), SODA 2017. Edge CSP with explicitly represented even delta-matroid relations.
- [Lower Bounds for Weighted Matroid Problems](https://doi.org/10.1145/3774814), discussion of exact matroid basis and distinction between representation and oracle models.
- [FPT Algorithms over Linear Delta-Matroids with Applications](https://drops.dagstuhl.de/storage/00lipics/lipics-vol388-esa2026/html/LIPIcs.ESA.2026.89/LIPIcs.ESA.2026.89.html), ESA 2026, related representation and feasibility algorithms.

GitHub code search for `delta-matroid` returned no matches; searches for `Pfaffian exact budget` and `matroid parity exact weight` returned unrelated or broad matches, not an identical theorem. The web literature search focused on exact weights, represented matroids, delta-matroid parity, and edge CSP. This supports only provisional novelty of the combined quantitative transfer, not a claim of worldwide first publication. Some of the component gadgets and Pfaffian expansions are standard.

## New deductions

The manuscript proves a tagged support identity with equality/inequality incidence connectors and an exact parity-corrected linear-size chain for globally projected optional indices, compiles the full resource profile to bounded-degree/height integer PIT, establishes witness recovery and delay bounds, and derives the stated applications. The user stipulated the correctness of the imported results. The paper and finite regression code are new deliverables in this response. No repository files were modified.
