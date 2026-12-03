# Source provenance and novelty check

Retrieved on 2026-12-02 from `VladimirReshetnikov/ProveIt`, main branch, via GitHub. The following are **Git blob SHAs**, not commit SHAs. The web catalog explicitly pins OpenAI's original sources to commit `3344da59991ed94f9ba711217b29c1d760badfa6`.

| File | Git blob SHA | Role |
|---|---|---|
| [docs/theorems/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md) | `8296a0f8ab14969a6409a2b3a0bf412afa739b73` | Index, survey of relevant local packages |
| [docs/theorems/web/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md) | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | Web catalog scope and vendor pins |
| [OpenAI combinatorics index](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/combinatorics/README.md) | `2d4475fd5e61db943f918a120538dfcc2da480d4` | Candidate families 159–192 |
| [170.1](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/combinatorics/170-sharp-logarithmic-exponents-for-off/170.1-the-sharp-logarithmic-exponent-of-r-5-t.md) | `056f09e5401fd88ee773b9fa60fdd6c2bb9031a2` | Main assumed input for s=5 |
| [170.2](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/combinatorics/170-sharp-logarithmic-exponents-for-off/170.2-sharp-logarithmic-exponents-for-fixed.md) | `46ec04d75762558ca72292fbae669f9ebefa358c` | Main assumed input for all fixed s>=6 |
| [Mixed Ramsey research README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/combinatorics/mixed_ramsey_research/README.md) | `d996f700707375b41906481f5dba6f11ecfc91fe` | Closest local off-diagonal result: multiple triangle colors, not budget caps |
| [Triforce Ramsey research README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/combinatorics/triforce_ramsey_research/README.md) | `2df044670d76f9f91cbee1a73dd10a7d0aaccad8` | Related multiplicity and removal problem, different setting |
| [Sparse canonical Ramsey manuscript](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/combinatorics/sparse_canonical_ramsey/sparse_canonical_ramsey.tex) | `8faa5c398a2a0b7ace8ce06250f70c7274af1841` | Different additive/canonical Ramsey setting; abstract and main statements examined |

Also inspected the top-level and web directory listings, OpenAI vendor index, summaries of families 160, 164, 171, 172, 175 and 189, and the full catalog statement of the Euclidean Ramsey classification. The survey was targeted rather than a complete read of 375 OpenAI families or all ProveIt packages. No repository modifications were made.

## Exact imported claims

- OpenAI 170.1: for every epsilon>0 and large integer t, `t^4/(log t)^(3+epsilon) <= r(5,t) <= C t^4/(log t)^3`. [Pinned original main statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Sharp-Logarithmic-Exponent-of-r-5-t-September-24-2026/build/introduction.tex#L11-L26).
- OpenAI 170.2: for each fixed integer s>=6 and epsilon>0 and large t, `t^(s-1)/(log t)^(s-2+epsilon) <= r(s,t) <= C_s t^(s-1)/(log t)^(s-2)`. [Pinned original main statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/build/sections/00-introduction.tex#L10-L23).
- Classical upper Ramsey bounds: Ajtai, Komlós, Szemerédi (1980), *A note on Ramsey numbers*, JCTA 29, 354–360. See [survey](https://www.dpmms.cam.ac.uk/~agt2/simple.pdf), §2.2; also described in the catalog's 170.2 background. Used for all clique sizes >=3, plus the elementary r(2,t)=t.
- Shearer (1995), *On the independence number of sparse graphs*, RSA 7, 269–271, [scan](https://www.cs.toronto.edu/~molloy/2427-25/readings/Shearer1.pdf), Corollaries 1–2. The average-degree statement and proof pointer are also [indexed here](https://erdosproblems.ai/wiki/library/extremal_graph_theory/shearer_1995_independence_number_sparse_graphs/corollary_2). Gives a factor log D/(D log log D) for fixed forbidden clique; no new AI-assisted independence bound is required.

## Targeted external comparison

Searches on 2026-12-02 for degree-constrained off-diagonal Ramsey, book Ramsey with growing clique, common-neighborhood budgets, and sparse chordal pattern counts located:

- Conlon, Fox and Wigderson, [Off-diagonal book Ramsey numbers](https://doi.org/10.1017/S0963548322000360) (2023): different book-versus-book regime.
- Dai, Fan and Lin, [The asymptotics of off-diagonal book Ramsey numbers](https://arxiv.org/abs/2610.38515) (2026): asymptotics for two book graphs with proportional page counts; not the family-versus-K_t problem here.
- Davies, Dhawan, Methuku, Nguyen, Seo, [Fractional colorings of K_r-free graphs with local demands](https://arxiv.org/abs/2611.04297) (2026): stronger logarithmic independence results; not used in the main proof.
- [OpenAI logarithmic independence result](https://erdosproblems.ai/wiki/library/extremal_graph_theory/openai_2026_logarithmic_independence_bound_clique_free_graphs): cited as an optional improvement only. Its statement gives an upper bound without log log losses in our proof; we do not assume or reprove it for the principal theorem.
- [Ramsey off-diagonal problem index](https://aixiv.online/problems/off-diagonal-ramsey-numbers): confirms the scope of the family 170 results, not a priority guarantee.

No matching joint phase diagram or chordal counting statement was identified in these targeted materials. The techniques use classical tools (neighborhood Ramsey bounds, Shearer's estimate, induced sampling, chordal perfect elimination); novelty lies in the conclusions and synthesis, not the basic lemmas. This is a candidate new result, not a certified historical first. No exhaustive priority check, formal Lean build, or independent expert review was performed.
