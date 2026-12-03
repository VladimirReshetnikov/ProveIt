# Source audit

Inspected with the GitHub connector: `VladimirReshetnikov/ProveIt`, branch `main`, whose observed head was `2d3415404560f46c76445d207f006150044b7051`.

Screened the package index in `docs/theorems/README.md` (265 packages), `docs/theorems/web/README.md` (Anthropic, OpenAI, AxiomMath and Hexagon catalogs), and the OpenAI family index. Read the relevant web theorem statement files for families 006.1 and 002.1 and the selected package sources. This was a targeted study, not a complete reading of all manuscripts or the entire 1.45 MB RESULTS.md.

| Source path relative to docs/theorems | Blob SHA observed | Role |
| --- | --- | --- |
| README.md | 0e27d0c72f87296dde2768a82ccdacdc537594f2 | Package inventory |
| web/README.md | 7c6887e3d6f9ab18c41c51a935a7d66ac425dd01 | Web catalog inventory |
| web/openai/number-theory/006-goldfelds-conjecture-densities-and-mean/006.1-goldfelds-analytic-density-conjecture.md | 78da6e208bcc6f282eccbf126cb62f5449ce039d | Assumption G: thm:main-density |
| web/openai/number-theory/002-the-full-bsd-formula-from-low-selmer/002.1-exact-birch-swinnerton-dyer-formula.md | 54f87dc834d258ebf88f839737f4aa2ab2e3d806 | Assumption B: thm:main |
| packages/number-theory/multiquadratic_rank_patterns/rank_patterns.tex | ead45ef2f53e34e457b3dc75a87034d59cfbfd51 | Local sign gates, individual rigidity, density selection |
| packages/number-theory/rank_flag_census/paper.tex | 4027e05aab563fbe7d1696cb2fc70dbc1267c289 | Single-curve tractability comparison |
| packages/number-theory/rank_spectra_and_operator_bounds_2026-12-01/papers/rank_spectra.tex | 76032f29191661ca7012d2d6a7651cc479046ad8 | Single-curve spectra and query comparison |
| packages/number-theory/twist-ranks-and-split-forests/twist-ranks.tex | 339a47335b96eb248f96a388aa73ae3012103bed | Joint affine common-twist comparison |
| packages/number-theory/universal_arithmetic_tower/tower.tex | b60d1959a1ebefb2ff94db29bef69e97bec889a8 | Simultaneous twist selection and BSD transfer comparison |

External literature checks (focused search):
- Provan and Ball, SIAM J. Comput. 12 (1983), 777–788, https://doi.org/10.1137/0212053: #P-completeness of counting bipartite vertex covers, equivalent by complement to counting independent sets.
- Costa and Lozano-Robledo, *Elliptic curve rank growth in multi-quadratic extensions*, https://arxiv.org/abs/2610.31925 (v2, 4 November 2026): related multiquadratic rank-growth work, not the joint graph encoding in its inspected abstract.

The new proofs use only G, B and the classical local root-number and BSD transfer tools explained in the paper. No GRH or ERH is used. The explicit root-number theorem uses neither G nor B. The recent catalog claims are accepted at the user's request, not independently certified. The external literature comparison is nonexhaustive.
