# Source provenance

Read via the GitHub connector on 1 December 2026.

## Accepted proof inputs

1. OpenAI math, family 020, *Squarefree values of quartics and power-free values of polynomials* (24 September 2026).
   - https://github.com/openai/math/blob/main/preprints/Squarefree-values-of-quartics-and-power-free-values-of-polynomials-September-24-2026/build/sections/01-introduction.tex
   - Git blob: `342efd84d3e2172d78b8bce570a6760761af522c`.
   - https://github.com/openai/math/blob/main/lean/docs/020.md
   - Used: the density theorem for each fixed irreducible quartic, with the local admissibility condition. The source also contains a separable-product and simultaneous-values corollary; this extension is not claimed as new here.
2. AxiomMath, *The extended Riemann hypothesis for totally real fields*.
   - https://github.com/AxiomMath/erh-totally-real
   - https://github.com/AxiomMath/erh-totally-real/blob/main/main.lean
   - Git blob: `1c51bd49311f6a23690c9d8a4d2de4bff6c333cc`.
   - Used: `LiteratureERH.totallyReal_poleRemovedZeta` interpreted as the zero-free half-plane for pole-removed Dedekind zeta functions, accepting the repository's three stated literature axioms.

## Scope of review

- https://github.com/anthropics/formal-math — catalogue inspected; no theorem imported into this proof.
- https://github.com/openai/math — README, catalogue, selected entries, and the source introduction and Lean scope note for family 020 inspected. The initially considered polynomial-difference transfer was abandoned to avoid duplication.
- https://github.com/AxiomMath/erh-totally-real — README and main theorem declarations inspected.
- https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/incoming — directory listing and selected archive TeX sources inspected, including `prime_polynomial_cubes.zip`, `totally_real_cubic_splitting.zip`, `sextic-prime-densities.zip`, `arithmetic_equivalence.zip`, `ai_math_research_extensions_2026-12-01.zip`, `ai_math_research.zip`, and `research_theorems_2026-11-30.zip`. The large `mathematical_research_notes.zip` could not be decoded from the available connector response. Not an exhaustive archive review.

Classical and related references are listed in the manuscript. The Git blob IDs record the source versions accessed, not proof-checker outputs. No source repository was modified.
