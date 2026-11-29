# Two powers suffice for the Katz derivative bound

Open **report.pdf** first. The first five pages give the proposed replacement for the one-curve sharpness argument and an exact digit criterion. The last two pages explain an independent simplification for induction in Shintani descent. The separate two-page **companion/pencil-note.pdf** treats the Galois weight-block argument. Both PDFs have editable, self-contained TeX sources.

## Source and scope

The repository is [VladimirReshetnikov/ProveIt](https://github.com/VladimirReshetnikov/ProveIt). The proof targets the five statements in [src/Main.lean](https://github.com/VladimirReshetnikov/ProveIt/blob/cb598e155abe988e665222b7865f30f2c10bebef/Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/Main.lean). GRH here concerns Dirichlet characters. The proposals in this archive concern proofs of intermediate lemmas in that development.

The proof-source revision is `cb598e155abe988e665222b7865f30f2c10bebef`. The later proposal-corpus check used `f5113b0d7c580651d0850da55758e235e3ab696b`. The guide and all Lean modules targeted here have identical Git blobs across those revisions. The later corpus has 17 package directories. At the final main-branch comparison, `5de4aafaf8fc5d50e4050a970dee52284c41c8ba`, the proposals tree had the same Git tree hash and the reviewed intervention modules were unchanged. The source audit gives the four candidate intervals in OneCurve, their caller counts, and their sizes. The 224 lines are a gross review surface. The general Lean results supplied with the review include alternative APIs and stronger theorems. Comparing the aggregate length of this research package to production code would not measure the size of a port.

The main machine-checked result is `FiniteKatz.power_witness_of_generator_change` in `lean/FormalGroupKatz.lean`. It derives the monomial witness at every order from a zero-constant generator with integral addition, equality of its substitution range with that of the scaled parameter, a bounded coefficient-ring map, the rescaling identity and unit conditions, and the numerical factorial norm identity at residue-norm powers. It works over a general nonarchimedean normed field. The companion single-generator statement is `power_witness_of_integral_formal_law`. Both use the checked finite maximum and exact endpoint. In the CM application the separate Legendre lemma and the source norm conventions identify the factorial input.

The mathematical arguments, Lean statements and computations have different scopes. The Lean transcript identifies exactly which declarations were checked. The row digit criterion is proved in the report and exercised by exact computations. The Shintani geometric identifications and the full pencil degree theorem have mathematical proofs with checked component lemmas. A build of a replacement within the GRH project and an independent end-to-end verification of its public theorems were outside these checks.

## Implementing the recommendation

1. Use the original maximum-norm sequence and its submultiplicativity. Identify its value at a power of the residue norm by applying the finite-row extremum theorem to the scaled parameter and using the exact factorial valuation. Apply the multiplicative return theorem with scale equal to the inverse of its base.
2. For the full local rewrite use the compatibility of row ideals under a change of generator. Read the addition law from the original coordinate and compute the endpoint with the degree-filtered parameter. Both give the same ideal because their integral substitution images are equal.
3. Preserve the signatures of `exists_monomial_max_norm_coeff` and `CMLattice.katz_divisibility_limit`. Check the two calls in `LeastValuation.lean` and run the ordinary project build before recording a net change.

Useful adapter locations are `Lib/CM/FormalGroup/IntegralParameter.lean` at lines 60 and 257 (coefficient-ring embedding and the substitution image), `FormalParameter.lean` at 131 and 223 (the same image via T and the scaled series), `Lib/CM/Integrality/LogTheta.lean` at 645 (integral addition), and `OneCurve.lean` at 279 (the normalized coefficient is a unit). Mathlib's `PowerSeries.smul_eq_C_mul` changes the scale expression to the checked multiplicative form.

## Archive contents

| Location | Purpose |
| --- | --- |
| `report.tex`, `report.pdf` | Proof, examples, source references, integration boundaries and Shintani proposal |
| `lean/` | Reusable Lean statements and proofs, built against the pinned Mathlib |
| `checks/replay.sh` | Compiles the included Lean sources in dependency order and replays their modules |
| `checks/check_jets.py`, `checks/check_ramified.py` | Exact finite-jet, multinomial and modular-return checks |
| `checks/check_root_flags.py` | Exhaustive rank-two semilinear fixed-point checks |
| `checks/source_audit.py` | Caller and interval inventory inside the pinned source tree |
| `evidence/` | Captured results, source identities, pinned proposal inventory and close historical comparisons |
| `companion/` | Affine-pencil note, its Lean proofs, exact matrix tests and specific prior-proposal comparisons |
| `SHA256SUMS` | Integrity hashes for each content file in the archive |

## Reproduction

Install the project's Lean 4.35.0 toolchain and the dependencies from its manifest. The Mathlib revision is `56a005855ea17e0b0958f73ec801ae140b0a1679`. From `Analysis/GeneralizedRiemannHypothesis/Lean/grh` in a checkout of the pin, run the following with the unpacked archive's absolute path.

```sh
lake exe cache get
lake env sh /absolute/path/to/grh-finite-katz-review/checks/replay.sh
lake env sh /absolute/path/to/grh-finite-katz-review/companion/replay.sh
```

From the unpacked archive, the arithmetic checks require only the Python standard library. The affine-pencil tests additionally use SymPy 1.14. The source audit expects the **repository root**, with the readable Lean source and proposal directories checked out at the proof-source revision.

```sh
sha256sum --check SHA256SUMS
python3 checks/check_jets.py
python3 checks/check_ramified.py
python3 checks/check_root_flags.py
python3 checks/source_audit.py /absolute/path/to/ProveIt
python3 companion/check_pencils.py
pdflatex report.tex
pdflatex report.tex
(cd companion && pdflatex pencil-note.tex && pdflatex pencil-note.tex)
```

Verify the supplied hashes before recompiling PDFs if your TeX installation embeds a different compilation timestamp. Each Lean transcript includes the named declarations' axiom lists. Independent replay uses the pinned distribution's `leanchecker`.
