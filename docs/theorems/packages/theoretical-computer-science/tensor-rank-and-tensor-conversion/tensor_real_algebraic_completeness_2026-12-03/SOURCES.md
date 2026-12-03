# Source audit

The GitHub connector was used to inspect the requested `docs/theorems` and `docs/theorems/web` directories on `main`, the top-level README, RESULTS.md, web README, web OpenAI category index, the Hexagon complexity catalog's LaTeX source, and selected theorem summaries. The main branch was reported at `fdcc22f0be577dd61bc98bca8ee1ac8bb2d31e55` during inspection. Individual file blob SHAs below were returned by the connector.

## Principal repository dependencies

1. [Hard asymptotic tensor conversion — full LaTeX source](https://github.com/VladimirReshetnikov/ProveIt/blob/fdcc22f0be577dd61bc98bca8ee1ac8bb2d31e55/docs/theorems/packages/theoretical-computer-science/asymptotic_complexity_research_2026-12-02_3/papers/tensor_order_complexity.tex), blob `eac40ea53a5fe71ae96af796516d91794ec938fa`. Theorem label `thm:cube-rate`, corollary `cor:real`, and final open questions. This prior result explicitly left co-exists-R-hardness open and supplied a coNP-hardness result. Its all-proper-grouping construction was succinct, not polynomial sparse.
2. [Web catalog, OpenAI family 379.1](https://github.com/VladimirReshetnikov/ProveIt/blob/fdcc22f0be577dd61bc98bca8ee1ac8bb2d31e55/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.1-euclidean-geometry-in-the-asymptotic.md), blob `f6a58c284d1bd7de5a938ce2659547c8286bfc15`. Lines 167–193 contain the spectral axioms and the Euclidean prices theorem. Original [OpenAI manuscript, theorem thm:main](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex#L39-L58).
3. [Coarsening-invisible obstructions](https://github.com/VladimirReshetnikov/ProveIt/blob/fdcc22f0be577dd61bc98bca8ee1ac8bb2d31e55/docs/theorems/packages/theoretical-computer-science/coarsening_spectrum_research/paper.tex). The theorem summary in RESULTS.md was inspected; it provides related context for invisibility constructions, not an additional dependency.
4. [Web README](https://github.com/VladimirReshetnikov/ProveIt/blob/fdcc22f0be577dd61bc98bca8ee1ac8bb2d31e55/docs/theorems/web/README.md), blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`.

## Standard external inputs

- V. Strassen, The asymptotic spectrum of tensors, J. Reine Angew. Math. 384 (1988), 102–152. Used in the form of the comparison theorem recalled by the companion note.
- M. Abrahamsen, A. Adamaszek, T. Miltzow, The Art Gallery Problem is exists-R-complete, J. ACM 69(1), Article 4 (2022), [DOI](https://doi.org/10.1145/3486220). Bounded ETR-INV completeness; also restated as Theorem 5 in [this 2025 SoCG paper](https://drops.dagstuhl.de/storage/00lipics/lipics-vol332-socg2025/html/LIPIcs.SoCG.2025.74/LIPIcs.SoCG.2025.74.html).
- G. Jeronimo, D. Perrucci, E. Tsigaridas, On the minimum of a polynomial function on a basic closed semialgebraic set and applications, SIAM J. Optim. 23(1) (2013), 241–255, [DOI](https://doi.org/10.1137/110857751). Theorem 1 was checked against the rendered second page of the [author preprint](https://mate.dm.uba.ar/~perrucci/On_the_minimum_pol_funct.pdf); the proof uses a weaker bound.

The acceptance of the recent Euclidean spectral input is the user's requested assumption. No independent verification of that source proof or exhaustive search of all prior art is claimed.
