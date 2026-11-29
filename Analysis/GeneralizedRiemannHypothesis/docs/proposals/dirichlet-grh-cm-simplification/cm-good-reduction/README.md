# One half-period coordinate for CM good reduction

Start with report.pdf. It gives the derivation of the scalar isogeny equation, a proof of the unit property including the dyadic place, its role in the Dirichlet GRH proof, and a comparison with earlier proposals. report.tex and status.tex are the complete LaTeX source. The main report compiles with two passes of pdflatex from the archive root.

## Candidate edit

The file lean/good-reduction.patch replaces the CM good-reduction argument in a single project module. lean/GoodReduction.lean is the exact resulting module. The public theorem and its three in-tree uses are identified in evidence/source-check.txt. The candidate removes 106 physical lines, of which 41 are nonblank, noncomment Lean lines. Both figures include the support code introduced by the replacement. The checks and certificates in this archive are standalone reviewer materials and are not needed in the project tree.

For the single-coordinate implementation, apply lean/direct/use-direct-valuation.patch on top of the main patch. This version uses the checked Landen orbit lemma directly and removes the Weber-coordinate conversion. It saves 95 physical lines and 24 code lines from the upstream module. The two totals are alternative implementations of the same idea.

The nearest antecedent is the compact GRH edition's Weber proof. Its one-direction class-orbit argument is credited in the report. The extra reduction is to pass to the squared translated half-period before computing isogeny identities. This also gives the full valuation profile directly.

## Reproduction

Use a checkout of VladimirReshetnikov/ProveIt at cb598e155abe988e665222b7865f30f2c10bebef. For the updated proposal comparison the revision is 5de4aafaf8fc5d50e4050a970dee52284c41c8ba. The relevant source files and guide are identical at those revisions. The Lean package pins Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.

From the extracted archive, replace the example checkout path below. The two Python source checks use the standard library. They operate on the baseline checkout and apply the composability test to a temporary copy.

    python3 checks/inspect_source.py /path/to/ProveIt
    python3 checks/check_composition.py /path/to/ProveIt

For standalone Lean replay, prepare the repository's pinned Lake dependencies, including Mathlib's build artifacts, then run

    bash checks/check_lean.sh /path/to/ProveIt

For the production-module test, set ARCHIVE to the absolute path of this extracted archive. From a disposable checkout of the indicated revision run the commands below. The first command modifies the checkout. The first build target checks the replacement. The second builds the final public module and its dependencies.

    git apply "$ARCHIVE/lean/good-reduction.patch"
    cd Analysis/GeneralizedRiemannHypothesis/Lean/grh
    lake build +Lib.CM.GoodReduction:olean
    lake build +Main:olean

## What the individual checks establish

| Source | Statement tested |
|---|---|
| checks/NormalizedCoordinate.lean | The formulas for the two curvatures and the discriminant, and elimination of the isogeny scale. |
| checks/GeometryCheck.lean | The half-period and two-coset calculation with actual Mathlib period pairs, Weierstrass functions and derivatives. A small record of explicit upstream premises isolates the geometric argument. |
| checks/QuotientChart.lean | The algebraic two-isogeny chart and target cross-ratio calculation. The analytic lattice identification is supplied separately. |
| checks/ScalarChecks.lean | The two scalar manipulations fed by the translated curve and transport formulas. |
| checks/LandenNorm.lean | A finite periodic orbit over a nonarchimedean normed field gives unit discriminant for any admissible scalar coefficient. |
| checks/Profile.lean | A unit discriminant at a nonunit coefficient fixes one of two possible radii. A single edge with unit endpoints preserves that choice. |
| checks/DirectMappedNorm.lean | The alternative single-coordinate proof, including its specialization to the actual ideal class group of a number field and the completed algebraic closure of the p-adics. |
| checks/MappedNorm.lean | The candidate's alternate Weber-coordinate computation, class translation, field embedding and unit conclusion, taking the geometric edge and discriminant formulas as inputs. |
| checks/check_cm_orbits.py | Exact lattice and marking checks, and 110-digit independent theta-constant calculations on three CM class orbits. Requires Python 3, SymPy and mpmath. The transcript is in evidence/cm-orbits.txt. |
| certificate/landen_certificate.pdf and its TeX | A second proof of the unit property using an explicit integer polynomial for the scaled abscissa and its reciprocal. |
| certificate/check_landen_resultant.py | Exact symbolic and finite-field tests of that polynomial and the sign in the orbit product. Requires Python 3 and SymPy. |

The evidence directory contains the Lean axiom reports, the source measurements, and the proposal comparison. The certificate's recorded exact outputs are in certificate/results.txt. See report.pdf for the scope of the integration verification. Original source and patch context are covered by the upstream notices in notices/.
