# Source provenance and scope

GitHub connector used to read the four requested repository records and their catalogue/README or directory listings. The mathematical dependencies for this note are only the two OpenAI preprints and standard exact algebra/Blackwell results. Other repositories provided context and were surveyed selectively, not exhaustively.

## Main dependency

- OpenAI, *Strongly polynomial linear programming*, November 24, 2026. Theorem 11 (p. 42), its rational-input polynomial-bit conclusion, and the absorbing-reachability observation (p. 43). Proposition 10 and pp. 44–45 already cover near-endpoint symbolic discounting and priority mean-payoff policies. The full-interval continuation in this note is distinct. The theorem and adjoining discussion were read and relevant PDF pages visually inspected. The premise is accepted rather than independently verified.
  - Repository commit: `3344da59991ed94f9ba711217b29c1d760badfa6` (November 25, 2026 UTC).
  - PDF blob: `af3a42230726632cc69175747c3b45856ff0275a`.
  - [Pinned manuscript](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Strongly-polynomial-linear-programming-November-24-2026/paper.pdf)
- OpenAI, *Turn-Based Stochastic Mean-Payoff Games in Deterministic Quasipolynomial Time*, October 5, 2026, result family 104. Used for the weaker fallback based only on zero-threshold decisions. Statement confirmed via catalogue and manuscript abstract. [Pinned PDF](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Turn-Based-Stochastic-Mean-Payoff-Games-in-Deterministic-Quasipolynomial-Time-October-5-2026/stochastic-mean-payoff-games.pdf). Blob `9822ecf41f16f6c944ae4a97e1a5c2e46d5dcfa9`. [Lean scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/104.md) does not establish formal coverage of the deterministic stochastic extension.

## Other requested repository inspection

- [Anthropic formal-math](https://github.com/anthropics/formal-math): README blob `3f0629d9ea71b866bfb52913c78a0309cddea0b1`; ETH README and challenge examined. Not a dependency.
- [AxiomMath ERH](https://github.com/AxiomMath/erh-totally-real): README blob `45d32957cf2ea12564176713cbfa745dd514d4a5`. Not a dependency.
- [ProveIt incoming](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/incoming): directory names surveyed and selected algorithmic notes inspected: binary convolution, sparse-plus-low-rank counting, quantile products, range quantiles, determinant-dependent ILP. No directly overlapping symbolic stochastic-game entry identified in this targeted inspection; not an exhaustive content review.

## Prior art (targeted check)

- [Gimbert–Zielonka 2010](https://arxiv.org/abs/1006.1402), Theorems 5–6, read via PDF including pages 17–19. Classical weighted priority payoff and Blackwell theorem; used only in application.
- [Gaubert, Grand-Clément, Katz, NeurIPS 2025](https://arxiv.org/abs/2506.18545), discount threshold bounds and sensitive optimality; related determinant separation.
- [Berthon, Katoen, Zhou, CONCUR 2025](https://doi.org/10.4230/LIPIcs.CONCUR.2025.9), polynomial reduction from stochastic parity games to simple stochastic games; prior work on stopping perturbations.
- [Parameter synthesis for Markov models: covering the parameter space](https://doi.org/10.1007/s10703-023-00442-x), parametric stochastic-game framework and rational functions. The present result enumerates the minimal vector value partition under strict contraction, with a pointwise solver as premise.

Priority remains provisional. No assertion that the global continuation theorem is absent from all prior literature.
