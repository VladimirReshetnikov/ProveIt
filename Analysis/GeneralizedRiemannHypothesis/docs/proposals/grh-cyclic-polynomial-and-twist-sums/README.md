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

## Review note on the twist second moment (28 November 2026)

This note records how much the mean value in `Lean/grh/src/Lib/Analytic/QuadraticTwist.lean` needs from the bound for the incomplete Jacobi sums, since that decides what any replacement of Pólya–Vinogradov has to deliver.

In `exists_summable_mul_norm_sum_jacobiSym_le` the term of a pair `(n, m)` with non-square odd part is bounded by the Gaussian decay `u |w(nu)| |w(mu)| ≤ C u^(1-2A) (nm)^(-A)` and by a bound `|∑_{v ≤ T²} (-v/k°)| ≤ C k^θ` with `k = nm`. The target is `M(n, m) T² u^(-2δ)` for all `T > 0` and `u ≥ 1/T`, with `M` summable.

- The power of `u` must satisfy `u^(1-2A+2δ) ≤ T²` for every `u ≥ 1/T` and every `T`, which forces `A = 3/2 + δ`: a smaller `A` fails for `T < 1` and a larger one for `T > 1`.
- Summability of `(nm)^(θ-A)` over all pairs then needs `θ < A - 1 = 1/2 + δ`.

So the argument needs square-root cancellation up to a power `k^δ`; the source uses `θ = 1/2 + δ/2`. This is not slack in the bookkeeping. At `u = 1/T` the weights keep the pairs with `n, m` up to about `T`, so `k` is about `T²`, and the terms must average `T^(1+2δ)`. The trivial bound `min(T², k)` for a non-principal character is about `T²` there and loses a full factor `T`. No elementary bound can therefore replace the Pólya–Vinogradov input; a replacement has to give `k^(1/2+ε)` for `k` up to `T²`, at least on average over `(n, m)`.

The Fejér weight of this proposal meets that requirement: completing the smooth sum over `v` with a kernel of non-negative Fourier coefficients gives `√k + T²/√k`. The summand `√k` is treated as in the source with `A = 3/2 + δ`. The summand `T²/√k` is treated like the square case with `A = 1/2 + δ`: it gives `T² u^(-2δ) (nm)^(-1-δ)`, which is summable over all pairs. Whether it is shorter than `Lib/Analytic/PolyaVinogradov.lean` (146 code lines, one caller) is what remains to be measured; only `lean/FejerFiber.lean` is written so far.
