# Source provenance and novelty boundary

Repository inspected with GitHub connector: `VladimirReshetnikov/ProveIt`,
branch `main`, pinned commit `e3d5504268d8f568f91f89127bf188c1b7583a61`.
The following files were fetched at that commit. Blob SHA-1 values are
reported by the connector. Links are immutable at the inspected commit.

| Path | Git blob SHA-1 | Role |
|---|---|---|
| [docs/theorems/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/e3d5504268d8f568f91f89127bf188c1b7583a61/docs/theorems/README.md) | `41cf162efb52bcd1da054634aa3538b260762a34` | Main index and overlap screen |
| [docs/theorems/web/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/e3d5504268d8f568f91f89127bf188c1b7583a61/docs/theorems/web/README.md) | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | Web catalogue scope |
| [web/hexagon_complexity_catalog.tex](https://github.com/VladimirReshetnikov/ProveIt/blob/e3d5504268d8f568f91f89127bf188c1b7583a61/docs/theorems/web/hexagon_complexity_catalog.tex) | `ae5b0eff3dfa8c66ec0da52249b22a640444242e` | Complexity survey, including C01–C30 |
| [web/openai/theoretical-computer-science/107-…/lean.md](https://github.com/VladimirReshetnikov/ProveIt/blob/e3d5504268d8f568f91f89127bf188c1b7583a61/docs/theorems/web/openai/theoretical-computer-science/107-matrix-multiplication-with-exponent/lean.md) | `220829f364c2ef0ddac333f1f611fa5f50fc1535` | Accepted numerical square exponent; rectangular formula for optional refinement |
| [packages/…/asymptotic_sum_formula/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/e3d5504268d8f568f91f89127bf188c1b7583a61/docs/theorems/packages/theoretical-computer-science/asymptotic_sum_formula/README.md) | `e28c0c9cb08a7fac5651e87661f94bc1ba0544a0` | Exact asymptotic sum formula, sufficient for lower bound |
| [packages/…/incidence_complexity/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/e3d5504268d8f568f91f89127bf188c1b7583a61/docs/theorems/packages/theoretical-computer-science/incidence_complexity/README.md) | `5f98962dce9878e7071e4d9875dc6d89d0fd85` | Related work, distinct product-poset setting |
| [packages/…/proveit_complexity_results_2026-12-02/README.txt](https://github.com/VladimirReshetnikov/ProveIt/blob/e3d5504268d8f568f91f89127bf188c1b7583a61/docs/theorems/packages/theoretical-computer-science/proveit_complexity_results_2026-12-02/README.txt) | `ac32ec4baa75cc76e02235a8af7d9c7c8ad422b9` | Related split square-zero algebra result |

The main README describes 307 research packages as delivered. Both the
main and web indexes, the web theoretical-computer-science family list,
selected Anthropic complexity statements, the 30-entry Hexagon complexity
catalogue, and selected adjacent internal packages were screened. This was
not a line-by-line review of every theorem in the 1.6 MB RESULTS.md file or
all 730 web manuscript entries. No source repository was modified.

## Imported results

- The web entry states `omega(F;1,1,1) = 9/4` for every field, in
  division-free formal arithmetic. Upstream source pinned at OpenAI/math
  commit `3344da59991ed94f9ba711217b29c1d760badfa6`,
  [MatrixExponent.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MatrixExponent.lean).
  The numerical theorem is accepted as requested, not independently rebuilt.
- The exact asymptotic sum package states the direct-sum formula in its
  Theorem 1.2; its square specialization gives the sum of the individual
  square asymptotic ranks. Classical Schönhage's sum inequality gives the
  needed lower bound even without accepting the general rectangular formula.
- The optional block-profile refinement records the rectangular exponent
  formula from the same web entry; it is not needed for the main bound.

## Classical literature and scope

- A. Schönhage, Partial and total matrix multiplication, SIAM J. Comput.
  10 (1981), 434–455.
- A. Wigderson and J. Zuiddam, *Asymptotic spectra: Theory, applications,
  and extensions*, Bull. Amer. Math. Soc. 63 (2026), 199–331,
  [DOI](https://doi.org/10.1090/bull/1880). Supports the classical
  asymptotic-rank/spectrum and direct-sum background.
- W. Baur and V. Strassen, The complexity of partial derivatives,
  Theoret. Comput. Sci. 22 (1983), 317–330.

Targeted web queries concerned acyclic quiver/path-algebra multiplication,
heavy-path algorithms, and asymptotic rank for direct sums. No matching
longest-weighted-path complexity law was identified in the returned
results. The search was selective and does not certify world-first
priority. The structural decomposition and ledger are the proposed new
contribution; the square exponent, direct-sum inequality, heavy-light
idea, and reverse-mode differentiation are not themselves claimed new.
