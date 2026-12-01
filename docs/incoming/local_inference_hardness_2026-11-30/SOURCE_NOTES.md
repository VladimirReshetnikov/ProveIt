# Sources, assumptions, and novelty search

Research date: November 30, 2026 (user-facing date).

## Imported mathematical input

The proof in `paper.tex` is an unconditional polynomial-overhead reduction from the generic permanent to local exact single-edge marginal inference. Its asymptotic lower-bound conclusions use the following premises, as authorized by the request to assume the repositories' claimed results correct.

1. **OpenAI — Circuit lower bounds for Hamiltonian cycle and the permanent.** November 24, 2026 edition, Theorem 1.1 (`build/intro.tex`, label `thm:main`). Commit `3344da59991ed94f9ba711217b29c1d760badfa6`. The theorem states a degree-component border lower bound `exp(c (log n)^2/(log log n)^2)` for the permanent in characteristic different from two. Real exact and complex ordinary-border lower bounds follow. Its README says the associated Lean development proves eventual superpolynomial exact circuit lower bounds; the displayed quantitative exponent is attributed specifically to the manuscript.

2. **Anthropic — VP ≠ VNP over every field.** `vp-vnp/Statement.lean`, `MainTheorem` and `MainTheoremApprox`, at commit `487d55985d80f85f6b749248c513ec43eae38336`. This provides an alternative `exp(c (log n)^(4/3))` permanent lower bound in characteristic zero. The new transfer does not depend on how either repository proves its lower bound.

3. **AxiomMath — erh-totally-real.** Commit `c578e9b1b80b7d649bde82eb8f0ff02d176ae301`, README and `main.lean` were examined. Their nonvanishing results motivated an alternative prime-expander direction. That direction was not selected; ERH is not used in the final proof.

The exact pinned URLs and content blob identifiers are in `source_manifest.json`.

## Contribution proved in this package

- The balanced `n+2` construction and its `z^2` permanent coefficient.
- Symmetric doubling with zero diagonal and zero row sums.
- Permanent reconstruction from simultaneous relabelings of one off-diagonal marginal.
- Even/odd dimension handling, with fixed diagonal `1/N`.
- Division-free recovery of a permanent from its square via the formal expansion at the identity.
- A generic positive base argument for arbitrary open correctness patches.
- Transfer to bounded-depth exact arithmetic computation trees.
- Exact and coefficientwise-border hardness of the order-`N-1` Taylor polynomial.
- Explicit marginal approximation and total-variation bounds showing why no numerical approximation hardness follows.

The derivative-of-log-normalizer identity, truncated power-series arithmetic, and polynomial identity principle are standard tools. The claimed contribution is their explicit combination with the balancing and symmetry constructions while preserving all stated input restrictions.

## Primary literature consulted for overlap

- Gonzalo Mena, Erdem Varol, Amin Nejatbakhsh, Eviatar Yemini, Liam Paninski, **Sinkhorn Permutation Variational Marginal Inference**, PMLR 118 (2020), 1–9. [Publisher page](https://proceedings.mlr.press/v118/mena20a.html). Establishes the classical permanent/permutation-inference connection and discusses approximation. It is not evidence of a new inference-hardness principle in general.
- Yusuke Watanabe and Michael Chertkov, **Belief propagation and loop calculus for the permanent of a non-negative matrix**, [arXiv:0911.1419](https://arxiv.org/abs/0911.1419). Related permanent and marginal methods.
- Alexander Barvinok, **Computing the permanent of (some) complex matrices**, version 2 (2014), [arXiv:1405.1303](https://arxiv.org/abs/1405.1303). Numerical approximation near the all-ones matrix. Such results are compatible with the exact arithmetic lower bound here.

## Search scope and outcome

Representative search phrases included:

- `permanent marginal rational circuit`
- `matching near uniform exact marginal complexity`
- `permanent arithmetic neighborhood lower bounds`
- `permanent doubly stochastic neighborhood hardness`
- `permanent symmetric doubly stochastic complexity`
- `matching marginal arithmetic circuit uniform`
- combinations of `fixed diagonal`, `offdiagonal`, `Taylor`, and `permanent`

These searches found standard counting/inference hardness, symmetric circuit restrictions, and near-uniform permanent approximation. They did not locate a theorem with this exact conjunction: one off-diagonal observable, symmetric doubly stochastic weights, fixed uniform diagonal, every positive open patch, a finite Taylor-jet reduction, and arbitrary-constant arithmetic lower bounds.

The search was targeted, not exhaustive. Nonappearance in results is not proof of novelty. No claim of priority, publication acceptance, independent human verification, or resolution of a previously named open problem is made.

## Verification and limitations

Independent mathematical reviews of the reduction checked the balancing identity, symmetric squaring, odd padding, the generic-base argument, comparison-tree extension, and border specialization. Their comments led to clarifications about arbitrary non-semialgebraic promise sets and the division-free border model.

The included exact rational scripts test finite examples. They do not reproduce or independently verify the imported permanent lower bounds, nor do they compile Lean proofs. The paper's formalization section is a plan only.

The symmetric input is a weight matrix; its entries are not assumed to equal the true marginals of the product-weight permutation law. The model includes all permutations, not only involutions.
