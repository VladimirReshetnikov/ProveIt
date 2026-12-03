# Sources and provenance

Research date: 2026-12-02. Repository inspected with the GitHub connector, including both requested theorem directory and its `web` subdirectory. No writes were made.

## Repository inventory consulted

- [ProveIt/docs/theorems](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems): README (blob `e77f14dca6c525c2247b10dc4cce616b5c4dec78`), package and web directory listings.
- [ProveIt/docs/theorems/web](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web): `anthropic`, `axiommath`, `openai` catalogue entries; [OpenAI combinatorics](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/web/openai/combinatorics) directory listing, including families 160, 161, 170, 171, 172, 189 and their selected summaries.
- The top-level packages/combinatorics listing and selected `ramsey-multiplicity`, `ramsey_jet_hierarchy`, `ramsey_helly_research`, `anchored_spherical_ramsey`, `sharp_common_core_research_2026-11-28` source/README entries were considered when selecting a direction. The work here is about graph Ramsey numbers, not Euclidean Ramsey recognition or Ramsey multiplicity.
- The primary imported repository result is [family 170.2, Sharp logarithmic exponents for fixed off-diagonal Ramsey numbers](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/combinatorics/170-sharp-logarithmic-exponents-for-off/170.2-sharp-logarithmic-exponents-for-fixed.md), blob `46ec04d75762558ca72292fbae669f9ebefa358c`.

## Primary repository dependency, pinned source

OpenAI Math, *Sharp Logarithmic Exponents for Fixed Off-Diagonal Ramsey Numbers*, 2026-09-24. [Pinned source directory](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/build/sections).

Commit `3344da59991ed94f9ba711217b29c1d760badfa6`. Relevant files and TeX labels:

| File | Blob SHA (where recorded) | Use |
|---|---|---|
| `00-introduction.tex` | `098eb1c1e1a155c7d5b4dc608527758523a5942a` | `intro:prime-construction`: d >= 5, q prime, N=floor(q^d log q), k=floor(q log(q)^(1+eta)) |
| `01-foundations.tex` | `a4caf964bda73501cf9af7279ce395d20fd15f03` | `base:flag-graph`, `base:incidence`, `base:rectangles`, `base:selection-entropy` |
| `04-marking.tex` | `e98c9d551057d87845f638b3a790b1488bfd3718` | `mark:marking`, `mark:entropy-upper`, deterministic forward scan |
| `05-compression.tex` | pinned commit above | `comp:step`: uniform constants/thresholds over laws with a fixed bound on domination and rectangle support, deterministic retained length, replacement context |
| `06-conclusion.tex` | `2ab882b46ef2527b1c0311b33059d84d61f29e63` | `end:construction`, `end:one-step-budget`, `end:final-budgets`, `end:parameter-contraction` |

The source explicitly states uniformity in the numerical bound on the domination constant, not just for the special initial bound 2. This permits the failure-event conditioning used in Lemma 2.1 of the new paper. The deterministic one-scan counting estimate is proved separately in Lemma 2.2. No source PDF was required: the pinned TeX text was used.

## External dependencies

- Bruno Andrades, Marcelo Campos, Robert Morris, *On the multicolour Ramsey numbers R(3,3,k)*, submitted September 23, 2026, revised September 24, 2026. [arXiv:2609.28455](https://arxiv.org/abs/2609.28455). The web-accessible text includes Sections 3–9. The PDF URL did not load in the research interface; the proof uses the HTML text, which omitted some displayed formulas. The needed inequalities are cross-checked against the prose and applications in the same paper. In particular:
  - Section 3.1, equation (9), Lemma 3.1: two base graphs and their blow-ups, deletion of pairs with common neighbours.
  - Lemma 4.1 and Lemmas 9.4–9.5: the open-pair estimate, with explicit equation (27) for the unbalanced case and the discussion after Lemma 4.1 for the quadratic case. The degree condition is part of the event, not a conditional distribution on the good event.
  - Lemma 4.2: partition intersection counting, replaced here by exact product-grid counting.
  - Lemmas 4.3, 4.5 and Definition 4.4: uniform spread and neighbourhood property, degree/codegree bounds. The proof of Lemma 4.3 invokes a base-graph property (Lemma 7.1), then samples subsets of the given fibres.
  - Lemma 8.1 and its proof: five alternatives. Case (b)'s separate caps are corroborated in the proof of Lemma 9.3; case (c)'s 4pm-fibre cover is explicit in Lemma 9.2; case (d)'s quadratic open-pair threshold in Lemma 9.4; case (e)'s size/open-pair/cover bounds in Lemma 9.5. The additional capture witness T inside the Y-neighbourhood appears in the proof of Lemma 8.1 immediately after Claim 8.3 (including the explicit statement at the end of the proof).
  - Lemma 2.2: Ajtai–Komlós–Szemerédi independence bound for graphs with few triangles. Used only for the known upper bound.
- Xiaoyu He and Yuval Wigderson, *Multicolor Ramsey Numbers via Pseudorandom Graphs*, Electronic J. Combin. 27(1) (2020), P1.32, [doi:10.37236/9071](https://doi.org/10.37236/9071). General off-diagonal multicolour upper bound (not new here).
- Noga Alon and Vojtěch Rödl, *Sharp bounds for some multicolor Ramsey numbers*, Combinatorica 25 (2005), 125–141, [doi:10.1007/s00493-005-0011-9](https://doi.org/10.1007/s00493-005-0011-9). Random-overlay precedent.
- Michel Talagrand, *Concentration of measure and isoperimetric inequalities in product spaces*, Publ. Math. IHÉS 81 (1995), 73–205. Classical convex-distance inequality.

## Novelty and limitations

The targeted search for mixed off-diagonal multicolour bounds with sharp logarithmic exponents identified the He–Wigderson general upper bound, the all-triangle ACM result, and the repository two-colour result. This is not a comprehensive novelty search. The contribution proposed here is the capture-or-rare lemma for fixed finite type graphs, the transfer theorem using convex-distance concentration, and the resulting mixed family. The mathematical proof imports the specified theorems and intermediate lemmas; it neither audits those manuscripts independently nor establishes historical priority. The external ACM HTML displays some missing equations, as noted above; source statements were triangulated with their proofs rather than reconstructed from the abstracts. No Lean proof is supplied.
