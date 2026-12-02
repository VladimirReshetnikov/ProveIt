# Source provenance and novelty boundary

Retrieved through the GitHub connector from `VladimirReshetnikov/ProveIt`, branch `main`, on 1 December 2026. Blob SHA values are the returned GitHub file-content identifiers. The selected web catalog pins the original OpenAI/math material to `3344da59991ed94f9ba711217b29c1d760badfa6`.

| File | Blob SHA | Purpose |
|---|---|---|
| [`docs/theorems/README.md`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md) | `15f7912a39bacc3e040300a0538689e061ea5d2a` | Screened package titles and catalog verification status |
| [`docs/theorems/web/README.md`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md) | `985b403abcdc6749a166aefe6a974b19fb85d911` | Web coverage, vendor layout, pinned snapshots |
| [`docs/theorems/web/openai/README.md`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/README.md) | not recorded | Screened numbered family index |
| [`242.1-single-fold-diophantine-representations.md`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/mathematical-logic/242-single-fold-diophantine-representations/242.1-single-fold-diophantine-representations.md) | `5b26cc13346ad4d32fdadf3839cceb9b9b644975` | Exact imported theorem, natural witness domain, complete uniqueness, unspecified arithmetic constants |
| [`242/lean.md`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/mathematical-logic/242-single-fold-diophantine-representations/lean.md) | `87c08d7c4f9b3b473ee6b791321157c0a4c3ce2d` | Formalization scope; declaration `OAI.SingleFold.main` |
| [`gapped_polynomial_thermodynamics_2026-11-30/README.md`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/gapped_polynomial_thermodynamics_2026-11-30/README.md) | `96d01f712a93c89b30853d0bc975f879182df76b` | Nearby noncomputable Gibbs states with fixed gap |
| [`polynomial_gibbs_trace_2026-11-30/README.md`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/polynomial_gibbs_trace_2026-11-30/README.md) | `a2a24e7c20c7ca638d0e9b3d524796621ef03f94` | Nearby exact thermal-degree realization |
| [`hagedorn_threshold_research/README.md`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/hagedorn_threshold_research/README.md) | `06e433b01f5ae4bd1e447d8c7a7928d2470fa2f5` | Nearby second-level thermal convergence classification |
| [`research_theorems_2026-11-30/README.md`](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/research_theorems_2026-11-30/README.md) | `dcb096eb64d8786bb7ee9ed90994c40064a34a62` | Nearby thermal-degree construction |

Other selected package summaries screened include polynomial injections, undecidable inversion, finite integral-point cardinalities, quadratic/symplectic dynamics, and nilpotent representation gaps. The new result deliberately uses a different dynamical mechanism from those and the thermal constructions. Not all proofs in the 160-package index or 375-family web index were read.

## Imported theorem

Original source statement: [OpenAI/math family 242, `thm:main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Single-fold-Diophantine-representations-September-24-2026/build/main.tex#L56-L64). Solution entry point as identified in the ProveIt web catalog: [Lean `OAI.SingleFold.main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/SingleFold/Main.lean). The theorem is accepted under the task premise, not independently rebuilt.

## Related literature search

Search queries included “undecidability spectral gap reversible Markov chain countable state space computable rational transition probabilities Poincare inequality”, “computability spectral gap Markov chains countable state space computable spectral gap right computably enumerable”, and “undecidable spectral gap discrete Schrödinger operator countable graph polynomial coefficients Markov chain”.

- Cubitt, Pérez-García, Wolf, [Undecidability of the spectral gap](https://doi.org/10.1038/nature16059), Nature 528 (2015), 207–211; [full proof](https://doi.org/10.1017/fmp.2021.15), Forum of Mathematics, Pi 10 (2022), e14. Their translation-invariant thermodynamic-limit problem differs materially from a single countable-state reversible operator.
- The search also found standard Markov-chain Poincaré and weak Poincaré methods (e.g. [On randomized step sizes in Metropolis–Hastings algorithms](https://doi.org/10.1007/s42081-026-00369-7)); the comparison and decay estimates in this manuscript are derived directly.

This limited search did not establish global priority. The proposed contribution is the specific combination of rational finite-range rates, fixed equilibrium, exact band-separated finite/infinite census, hierarchy completeness, computable projection action and sharp uniform covariance exponent. The dense exact-gap value theorem is separate. No claim is made that Markov-chain spectral-gap undecidability, weak Poincaré methods, or Diophantine Hamiltonian encodings are new in themselves.
