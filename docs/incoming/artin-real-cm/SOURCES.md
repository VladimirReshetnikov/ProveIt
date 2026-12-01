# Sources used

Repository states read on 30 November 2026.

| Repository | Commit | What is used |
|---|---|---|
| `AxiomMath/erh-totally-real` | `c578e9b1b80b7d649bde82eb8f0ff02d176ae301` | `main.lean`: `totallyReal_uniformSign`, `totallyReal_poleRemovedZeta` (Theorem AX of the paper); definitions `ERH.IsEvenRayChar`, `ERH.IsOddRayChar`, `ERH.IsUniformSign` in `lean/New/Reduction/UniformSign.lean`; `entireRayHeckeL` in `lean/Lib/Analytic/HeckeHalfPlane.lean`. The theorems there depend on three axioms in `external.lean` (Yuan–Zhang, Dasgupta–Kakde, Dasgupta–Kakde–Silliman–Wang). |
| `openai/math` | `3344da59991ed94f9ba711217b29c1d760badfa6` | `preprints/The-Quasi-Riemann-Hypothesis-September-30-2026`, Theorem 1.1 (Theorem OA of the paper): no zeros in Re s > 7/8 for finite-order Hecke L-functions over Q(sqrt(-3)) and for Dirichlet L-functions. |
| `anthropics/formal-math` | `487d55985d80f85f6b749248c513ec43eae38336` | Not used in any proof. `zeta23` is discussed in Remark 8.1. |

Nothing in these repositories was re-verified. No Lean code was built.

Published literature cited for the transfers in Theorem D was checked only as far as stated in the paper:
abstracts and the theorem statements quoted there. Remark 6.2 (class number one for CM fields) is explicitly
marked as not audited.
