# CM homotheties and the translated theta bound

The candidate `FiniteLattices.lean` replaces the same-named module under
`Analysis/GeneralizedRiemannHypothesis/Lean/grh/src/Lib/CM/` at
`82d756a44de7a44a0a1a14ce974856bad9a1a835`. It uses the existing
`Lib.CM.GoodReduction` import and can be tried in a separate configured
checkout. Its public theorem has the same hypotheses, conclusion and name.

Each ideal class needs one representative. The normalized theta sections are
carried to each other by the degree-one scalar isogeny. Translation covariance
then transports every value of the Gaussian-weighted section, so the range is
bounded on a finite union of compact sets. The upper bound used in the integral
vacuum requires only this compactness conclusion.

`CMHomothetyCore.lean` gives independent Lean proofs for normalized uniqueness
in a line of functions, translation covariance at zero, finite representative
bounds, scaled-ideal membership and area scaling. The file uses Mathlib only. It is a verification file
and is not an import of the proposed replacement. `core-check.txt` records the
axioms and `checker-replay.txt` the successful independent kernel replay. To
repeat this check, run `bash replay.sh /path/to/configured/grh` with the project's
Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

Run `python3 audit_cm.py /path/to/ProveIt` with the relevant Git objects and the
pinned source tree checked out. The audit compares the two source texts,
recomputes the target blob and scans the project for external uses of the
upstream file's declarations. The candidate and core were inspected separately.
The candidate application to the project's number-field, theta and ideal-class
interfaces still needs an integrated project build.
