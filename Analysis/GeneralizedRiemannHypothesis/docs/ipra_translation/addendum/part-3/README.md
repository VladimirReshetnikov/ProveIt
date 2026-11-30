# Finite witnesses for the translation of Dirichlet GRH into iPRA

Read **report.pdf**. The report extends the base translation and both parts of the addendum at ProveIt revision `29644a22c50a9f8ffff06c90e50f0f97ceb41f64`. The target is the exact object judgment `Prf PRAAx [] RiemannIPRA.GRH`. The closed proof remains open.

## Reproduce the work

From this directory, with Python 3.10+ and assertions enabled:

    python3 -B verify.py

With Lean 4.32.0 and the optional mpmath package:

    python3 -B verify.py --lean --numeric

The Lean build uses only the standard library. Put the executable on PATH or set the environment variable LEAN. The arithmetic replay compiles in an empty temporary directory, verifies 13 imported source blobs and checks the axiom reports for 12 public theorems. The standalone CM Lean file separately evaluates the divisor scan and reduced-form count. The high-precision d=23 comparison is a numerical cross-check. The d=9239 intervals use integer outward rounding. See `provenance/replay.txt` for the combined run.

    latexmk -pdf -interaction=nonstopmode -halt-on-error report.tex

Two passes of pdfLaTeX on a standard TeX Live installation also suffice. Keep the top-level TeX files together.

## Contents and proof scope

| Files | Result |
| --- | --- |
| report.tex, report.pdf and section TeX files | Full report, proofs, bounds, logical dependencies, and an obligation-by-obligation ledger in the last section |
| formal_artifacts/LogFloor.lean | iPRA object derivations for the literal log floor and positivity of the actual prime product |
| formal_artifacts/RawEndpoint.lean | Checked receiver of two raw product inequalities at the original price |
| formal_artifacts/UnitDegree.lean | The degree-one, first-coefficient specialization of rootDegree equals one at all bases at least two and all exponents |
| checks/disk_bounds.py | Two primitive recursive witness transformations, using semantic finite-field arithmetic for the integer matrix, plus manageable exact regression tests |
| checks/positive_step.py | Exact backward clocks for finite positive continuation |
| checks/upstream/ | Byte-pinned copies of the repository disk predicate and its evaluator |
| checks/cm_9239.py and checks/CM9239.lean | Reduced forms, period and model intervals, and the thin simultaneous twist box at the first progression prime |
| checks/cm_unit_jets.py | Exact low-degree isogeny, period and derivative identities with an optional independent numerical check |
| quant_artifacts/ | Signed-height, splitting and paired-selection examples and controls |
| provenance/ | Immutable source map, antecedent formula pin, replay transcript and report revision |

The analytic transformations and the finite-horizon positivity theorem are paper proofs. Their worst-case witness bounds are much too large for a numerical strategy for GRH. Default checks run only the small examples and compute bounds symbolically. The signed-height theorems use presented algebraic ratio and denominator tables. Their application at growing automorphic levels requires a uniform producer of such tables. The guide and selected analytic Lean declarations were inspected at source level. The full analytic project was not rebuilt.
