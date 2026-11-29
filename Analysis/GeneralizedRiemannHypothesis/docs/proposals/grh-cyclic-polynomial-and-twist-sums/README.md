# Two simplifications of the ProveIt GRH proof

Open **report.pdf** for the complete mathematical arguments. Section 2 proves the exact minimal polynomial of the spherical Hecke operator on a cyclic space. Section 3 recovers the three local conclusions used by the project, including pairing against arbitrary pro-p Iwahori-fixed vectors. Section 4 gives a second proof using two companion matrices. Appendix A replaces the incomplete character sum in the auxiliary-twist second moment by a positive finite Fourier weight.

**Status.** These are proposals with mathematical proofs and tested Lean components. The combined matrix characteristic-polynomial identity and its exact gcd reduction under the stated spectral hypotheses are machine checked. The adapters into ProveIt's Hecke modules, the analytic dyadic adapter, and a full GRH build remain outstanding. The 271-line and 381-line figures are gross source windows containing reusable content, comments and declarations. The 12 standalone Lean files span 749 physical lines across both proposals, including the alternative Hecke proof, cross-checks, and reusable intermediate statements. Net savings after porting have not been measured.

## Reproduce

Keep report.tex and supplement.tex together. With TeX Live, run

    latexmk -pdf -interaction=nonstopmode -halt-on-error report.tex

To replay the standalone proofs, use the following command from a configured GRH project at the pinned revision or its pinned Mathlib checkout.

    lake env bash /absolute/path/to/checks/replay_lean.sh

The project uses Lean 4.35.0 and Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679. The runner builds dependencies before RatioSynthesis.lean and puts intermediate files in a temporary directory.

    python3 checks/check_companions.py
    python3 checks/check_fejer.py

The matrix examples use SymPy and exact Gaussian rational arithmetic. They reconstruct a Krylov dependence from the spherical moments before checking it against the predicted gcd. Fourier weight tests use the Python standard library, floating point for sampled masses and integer arithmetic for Jacobi correlations.

## Lean sources

| File | Result checked |
| --- | --- |
| MeansFromRecurrence.lean | Gram action and scalar spherical mean on a generator from the forward and adjoint recurrences. |
| CyclicNumerator.lean | Vector and scalar Horner recurrences and the normalized scalar resolvent formula. |
| ResolventDet.lean | Determinant of the rank-one perturbation of a resolvent matrix. |
| RatioSynthesis.lean | Combines the Horner and determinant calculations into a polynomial identity over an infinite field. |
| CyclicPolynomial.lean | Joined theorem giving the exact gcd quotient from the normalized recurrence, splitting and root-disjointness hypotheses. |
| CyclicDefect.lean | A cyclic vector detects left eigenfunctionals and the Gram law forces strict spectral separation. |
| ReducedRatio.lean | A cross-multiplied polynomial identity and disjoint roots give the exact reduced denominator. |
| DivisorReflection.lean | Finite termination and first differences give multiplicity reflection and the reflected root string. |
| KernelAgreement.lean, CommonFactor.lean | The alternate proof's common invariant kernel and its exact block characteristic factor under quotient coprimality. |
| MomentDetection.lean | Under adjoint cyclicity the scalar moments detect polynomial annihilation on the generating vector. |
| FejerFiber.lean | Exact squared mass on every residue fibre and lower bound on the original interval. |

Run the following to verify the pinned sources and every catalogued proposal blob in a ProveIt checkout that contains the pinned commit.

    python3 checks/check_pin.py /path/to/ProveIt

The source pin, proposal inventory, overlap analysis, Lean output and example outputs are under evidence/.
