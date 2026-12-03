# Sources

| Used for | Source | How used |
|---|---|---|
| Riemann hypothesis for Dirichlet L-functions as a given | ProveIt, `Analysis/GeneralizedRiemannHypothesis`, input theorem `src:thm:dgrh`, commit `7dbfc69858fa` | assumed in Corollary 1.3 only |
| `n_2(p) < (log p)^2` for `p >= 5` | same article, `dir:thm:published`(a), which quotes Lamzouri, Li, Soundararajan | quoted |
| least prime outside a proper subgroup of `(Z/qZ)*` is below `2 (log q)^2` under the hypothesis | E. Bach, Math. Comp. 55 (1990), 355–380; statement confirmed from the abstract at ams.org and from the introduction of arXiv:1309.3595 | quoted, for `n_3(p)` |
| cost of the one-at-a-time search for square roots | Dumas, Pernet, Sedoglavic, arXiv:2001.04109, Section 3 (search-result excerpt only) | quoted for comparison |
| law of cubic reciprocity | Ireland and Rosen, Chapter 9, Theorem 1 | quoted from memory; the computation built on it is checked numerically (Check 3: 9,990 decisions) |
| remainder trees | Bernstein, "Fast multiplication and its applications" | quoted from memory |
| `M(n) = O(n log n)` | Harvey and van der Hoeven, Ann. of Math. 193 (2021) | quoted from memory |
| faster discrete logarithms in p-groups | Sutherland, Math. Comp. 80 (2011), 477–500 (abstract seen) | mentioned; a simpler bound is proved in the note |
| root extraction given a non-residue | Adleman, Manders, Miller, FOCS 1977 | mentioned |

The comparison bounds for cube roots (`n^(4+o(1))` by exponentiation,
`n^(3+o(1))` by symbols) are my own estimates of the textbook procedure, not
quotations.
