# Source inspection and verification boundary

GitHub connector inspection, December 1, 2026; `main` paths below. The theorem catalog states explicitly that its packages are not yet independently checked/formalized. Blob IDs identify the exact text inspected, not a claim about all the source proofs.

| Repository path | Git blob SHA |
| --- | --- |
| [docs/theorems/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/README.md) | `fb5db31559174d35e51da1d701c7432afa0414da` |
| [docs/theorems/RESULTS.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/RESULTS.md) | `b12828990f666214d44fa678c73252835285be4f` |
| [docs/theorems/web/README.md](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/README.md) | `985b403abcdc6749a166aefe6a974b19fb85d911` |
| [OpenAI 242.1 statement](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/web/openai/mathematical-logic/242-single-fold-diophantine-representations/242.1-single-fold-diophantine-representations.md) | `5b26cc13346ad4d32fdadf3839cceb9b9b644975` |
| [Quintic Gibbs ensembles](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/mathematical-physics/polynomial_gibbs_trace_2026-11-30/polynomial_gibbs_trace.tex) | `7a54d65d9eb6a17f3347294ddafbf79e42543c81` |
| [Noncomputable thermal equilibrium README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/mathematical-physics/noncomputable_thermal_equilibrium/README.md) | `06cc0000a4f2669e0ef837a349b4b639ede107e7` |
| [Arithmetically universal relaxation spectra](https://github.com/VladimirReshetnikov/ProveIt/blob/main/docs/theorems/packages/mathematical-physics/arithmetically_universal_relaxation_spectra/paper.tex) | `68b7c8eb73c51a9bb036e79b702adfc0570af635` |
| [GRH project README](https://github.com/VladimirReshetnikov/ProveIt/blob/main/Analysis/GeneralizedRiemannHypothesis/README.md) | `6e142fd434789b145cb89dfd8af05a4178993d33` |

The sole nonstandard mathematical input is the single-fold theorem `thm:main` of [OpenAI family 242](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Single-fold-Diophantine-representations-September-24-2026/build/main.tex#L56-L64), as reported in the web catalog. It is treated as a premise, not independently rebuilt. No GRH or ERH theorem is needed. The compiler is a modification of the quintic penalty approach from the thermal packages, including [Programmable Hagedorn temperatures](https://github.com/VladimirReshetnikov/ProveIt/tree/main/docs/theorems/packages/mathematical-physics/programmable_hagedorn_temperatures).

The index was screened for computable occupation moments, critical moments, thermal observables and size-biased states. Existing relevant packages treat noncomputable traces, divergence of occupation moments, effective regularization, programmable convergence boundaries, and computable stationary distributions with undecidable relaxation spectra. The new clocked relation differs by making finite spectral fibers explicitly enumerable while the unbounded observable carries halting information. The report gives a simultaneous hierarchy in one Hamiltonian and a separate exact excess-value realization.

Targeted external prior-art search found:

- [A constructive law of large numbers](https://cs-web.bu.edu/faculty/gacs/papers/constr-prob.pdf), Example 2.3: abstract computable probability distribution with noncomputable finite expectation. This already establishes the abstract separation, so novelty is claimed only for the constrained polynomial realization and its additional exact conclusions.
- J. C. Baez and M. Stay, [Algorithmic thermodynamics](https://doi.org/10.1017/S0960129511000521), 2012: computability transitions in program-space statistical mechanics.
- H. Fawzi, O. Fawzi, S. O. Scalet, [Certified algorithms for equilibrium states of local quantum Hamiltonians](https://doi.org/10.1038/s41467-024-51592-3), 2024: certified equilibrium computations in a different local many-body framework.

This is not an exhaustive literature search; it cannot establish historical priority. The new proofs are human-readable and diagnostic tests are finite, not machine-checked verification of the universal result.
