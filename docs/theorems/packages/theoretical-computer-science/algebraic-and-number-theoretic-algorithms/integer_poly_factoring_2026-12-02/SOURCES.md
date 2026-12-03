# Source audit

Inspected through the GitHub connector on 2 December 2026, `VladimirReshetnikov/ProveIt`, ref `main`. Blob SHAs identify the retrieved content. The recursive root tree was truncated, so the package and web subtrees were fetched separately; both returned complete trees. Inspection was targeted by filenames, the main index, complexity catalogs and selected relevant theorem statements; it was not a full proof audit.

| Repository path (relative to `docs/theorems/`) | Git object SHA | Role |
|---|---|---|
| `README.md` | `41cf162efb52bcd1da054634aa3538b260762a34` | Main index of 307 research packages; locates finite field and root extraction packages |
| `packages/` | `8b6977e00aa00cee5d1ce569540d2e4fffd9de4c` | Recursive subtree, 4,338 entries, not truncated |
| `web/` | `e27806087e67ba55a1b37d50b25b917fe235c1f9` | Recursive subtree, 1,946 entries, not truncated |
| `web/README.md` | `7c6887e3d6f9ab18c41c51a935a7d66ac425dd01` | Vendor catalog organization and pinned upstream snapshots |
| `highlights.tex` | `df99e0cd7062de5c9cf5b19486d402d9ecc33d3e` | Entry B05, prime-field factoring; B03, integer arithmetic |
| `proveit_consequential_results.tex` | `8f89e5fe43d43304005b49fb100c017b1e54eee7` | Selected relevant prime-certificate results; not a recombination theorem |
| `web/openai/theoretical-computer-science/142-deterministic-polynomial-factorization/142.1-deterministic-polynomial-factorization.md` | `1ec36a2dd6c05e7310f8c67e8b54c67286bdcce0` | Main accepted input: deterministic prime-field factorization, theorem `thm:factorization`, fixed exponent 10^12 |
| `web/openai/theoretical-computer-science/109-integer-multiplication-below/109.1-integer-multiplication-below-n-log-n.md` | `6f78ce7d697d35294f7b79fc83a76776f9a58d40` | Accepted integer arithmetic theorem and exact division/square-root corollary |
| `packages/theoretical-computer-science/finite_fields_deterministic_2026-12-02/paper.tex` | `c51afe880de056d7b742725c5f0a07645be26841` | Extension-field consequences of family 142.1, Input A and main theorems |
| `packages/theoretical-computer-science/deterministic_roots_2026-12-02/paper.tex` | `aabd818501a0ce7f1939bf94ec4eb6e637b51c69` | Quasi-quadratic root extraction mod prime; not a global rational factorization theorem |
| `web/hexagon_complexity_catalog.tex` | `ae5b0eff3dfa8c66ec0da52249b22a640444242e` | C15 finite-field factoring (Tang, 2611.00135v3); C16 integer factoring (Shunia, 2610.00711v1), distinguished from polynomial factoring |

The catalogue 142.1 and 109.1 statements identify upstream OpenAI commit `3344da59991ed94f9ba711217b29c1d760badfa6`. The paper uses the stated 142.1 theorem as requested, not as an independently checked theorem. The exact recombination proof does not require that input if local factors are supplied; a classical deterministic finite-field algorithm is available at cost polynomial in the numerical prime.

## Literature checked

- Lenstra, Lenstra, Lovász, *Factoring polynomials with rational coefficients*, Math. Ann. 261 (1982), 515–534.
- von zur Gathen, Gerhard, *Modern Computer Algebra*, 3rd ed. (2013), standard fast arithmetic and Hensel lifting.
- van Hoeij, Novocin, *Gradual sub-lattice reduction and a new complexity for factoring polynomials*, [arXiv:1002.0739](https://arxiv.org/abs/1002.0739), Theorem 7 and comparison table on PDF page 11 (checked the table visually).
- [FLINT documentation, Factoring polynomials over the integers](https://flintlib.org/doc/algorithms/polynomials/factoring-integers.html), sections on Zassenhaus and lattice recombination, accessed 2 December 2026; explanatory comparison only.
- Iravanian, *Integer Polynomial Factorization by Recombination of Real Factors: Re-evaluating an Old Technique in Modern Era*, [arXiv:2410.15880](https://arxiv.org/abs/2410.15880), 2024. Classical meet-in-the-middle subset-sum ideas have been applied to real-factor recombination. The present proof concerns exact modular logarithmic-derivative signatures with a single deterministic shift and compressed partition recovery. This search did not establish absolute novelty.
