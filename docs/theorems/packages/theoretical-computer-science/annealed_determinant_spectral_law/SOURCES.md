# Source audit

Fetched on December 2, 2026, using the GitHub connector. No repository edits were made.

## Catalog inspection

Repository: https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems

- `docs/theorems/README.md`: blob `ebc6898025d9c5460a606c5aac0a3a775f322c18`. Read the category headings and the theoretical-computer-science package list.
- `docs/theorems/web/README.md`: blob `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01`. Read vendor layout, source snapshot information, and Hexagon catalog coverage.
- `docs/theorems/web/hexagon_complexity_catalog.tex`: blob `ae5b0eff3dfa8c66ec0da52249b22a640444242e`. Inspected section headings and selected profile titles.
- `docs/theorems/web/openai/theoretical-computer-science/README.md`: read the family index.
- `docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/README.md`: blob `92b6cf9ab0e5bd915d630024d9efd9eb649a71a1`. Read the family synopsis and manuscript list.
- Inspected package listings and summaries for `rank_two_annealed_determinant`, `block_holant_research`, `mass_budget_counting`, `integer_poly_factoring_2026-12-02`, `stochastic_matching_research_2`; inspected listing for `rank_error_verification`. These were selection candidates, not assumptions in the proof.

## Selected package

[Rank-two complexity threshold for expected determinants](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/theoretical-computer-science/rank_two_annealed_determinant).

- `paper.tex`: blob `ffe7dd85a146957c71eee3849f6c72aa44a33bac`. Read the main theorem, matching identity, approximation recursion, exact hardness proofs and further questions. The original uses a diagonal rank-two ensemble; its graph deletion approximation is not asserted for noncommuting updates.
- The new proof independently establishes the spectral law and approximation for arbitrary PSD ranks, and gives an explicit noncommuting hardness reduction.

## Imported statement

[Web family 379.3 statement catalog](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/theoretical-computer-science/379-euclidean-tensor-geometry-and-its/379.3-circuit-lower-bounds-for-hamiltonian.md), blob `a96dc83692307ec16a3f01b75e42f55440d3d06b`.

Theorem `thm:main`, [pinned original source](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/intro.tex#L22-L32), asserts a degree-component border-size lower bound `exp(Omega((log n)^2/(log log n)^2))` for the permanent outside characteristic two. Here only the real characteristic-zero case is used. We assume the catalogued theorem correct as instructed; no independent validation or new formalization of the imported result was performed.

## Relevant established methods

- Marcus, Spielman, Srivastava, *Interlacing families II: Mixed characteristic polynomials and the Kadison–Singer problem*, Ann. Math. 182 (2015), 327–350. https://doi.org/10.4007/annals.2015.182.1.8. Classical real stability and barrier framework, especially Lemma 5.8 and first-derivative shifts. The new proof uses imaginary-translation averages and proves the barrier inequality for those operators.
- Barvinok, *Combinatorics and Complexity of Partition Functions*, Springer, 2016. https://simons.berkeley.edu/sites/default/files/docs/11170/barvinok.pdf . Classical polynomial interpolation for zero-free partition functions.
- Valiant, *The complexity of computing the permanent*, Theor. Comput. Sci. 8 (1979), 189–201. Classical #P-hardness.

Targeted public searches for real-rooted mixed determinant polynomials, imaginary shifts, rank-two matching polynomial analogues, and zero-free interpolation were performed. This was not a complete review of all theorem packages, vendor manuscripts, or mathematical literature. Novelty is proposed relative to the selected source; absolute historical priority is not established.
