import IPRADerivations.Analysis.Polynomials.RootFinding.Characteristic.GaussianCharacteristicDeterminantProduct
import IPRADerivations.Analysis.Polynomials.RootFinding.Characteristic.GaussianCharacteristicPrecisionShift
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifference

/-!
# A uniform error bound for the actual finite scalar determinant

The determinant is read from the constant characteristic coefficient of
the matrix of negative entries. The existing coefficient sensitivity bound
therefore gives a bound on the original determinant of arbitrary rational
observations, with no inverse or distinctness assumptions.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.GaussianScalarDeterminantVariation

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianScalarDeterminant (scalarDet)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianCharacteristicFactorBounds (entryBounds entryDistances entry_bound_at entry_distance_at)
open GaussianCharacteristicSensitivity (sensitivity returned_coefficient_error)
open GaussianCharacteristicDeterminantProduct (entryF characteristic_constant)
open GaussianMatrixNames (sample subst_sample sample_shape sample_lookup)
open GaussianRationalMetric (qnegative bounded distanceBounded)
open GaussianRationalReciprocal (bounded_negative bound_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianNamedDifference (negative_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem negative_entry (A N r j : PTm n) (hr : Γ ⊢[PRAAx] lt r N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (sample entryF N zero A) r j ≐ qnegative (cell A r j) := by
  have atEntry : Γ ⊢[PRAAx] GaussianMatrixNames.entry entryF r j zero A ≐ qnegative (cell A r j) := by
    simpa [entryF, GaussianMatrixNames.entry] using
      toPR_eq (Γ := Γ) (qnegative (cell (var 3) (var 0) (var 1)) : PTm 4) ![r,j,zero,A]
  exact (sample_lookup entryF N zero A r j hr hj).eqTrans atEntry

private theorem negative_bounds (A N B : PTm n) (h : Γ ⊢[PRAAx] entryBounds A N B) :
    Γ ⊢[PRAAx] entryBounds (sample entryF N zero A) N B := by
  refine .allI (.impI (.allI (.impI ?_)))
  let sh (z : PTm n) := Syn.shift (Syn.shift z)
  let E := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let Δ := lt (var 0) (sh N) :: E.map Fm.shift
  let i : PTm (n+2) := var 1
  let j : PTm (n+2) := var 0
  have hs : Δ ⊢[PRAAx] entryBounds (sh A) (sh N) (sh B) := by
    have h1 : E ⊢[PRAAx] entryBounds (Syn.shift A) (Syn.shift N) (Syn.shift B) := by
      simpa only [E, Fm.shift, Syn.shift, GaussianCharacteristicFactorBounds.subst_entryBounds] using h.shift.wk
    simpa only [Δ, sh, Fm.shift, Syn.shift, GaussianCharacteristicFactorBounds.subst_entryBounds] using h1.shift.wk
  have hi : Δ ⊢[PRAAx] lt i (sh N) := by
    simpa only [Δ, E, i, sh, Fm.shift, Syn.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one] using
      (Prf.hyp0 : E ⊢[PRAAx] lt (var 0) (Syn.shift N)).shift.wk
  have value := negative_entry (sh A) (sh N) i j hi Prf.hyp0
  have disk := bounded_negative _ _ _ (le_refl one) (entry_bound_at (sh A) (sh N) (sh B) i j hs hi Prf.hyp0)
  simpa only [Δ, E, sh, i, j, Syn.shift, subst_sample, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Fin.succ_zero_eq_one] using
    bound_congr value.eqSymm (.eqRefl _) (.eqRefl _) disk

private theorem negative_distances (A C N P Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (h : Γ ⊢[PRAAx] entryDistances A C N P Q) :
    Γ ⊢[PRAAx] entryDistances (sample entryF N zero A) (sample entryF N zero C) N P Q := by
  refine .allI (.impI (.allI (.impI ?_)))
  let sh (z : PTm n) := Syn.shift (Syn.shift z)
  let E := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let Δ := lt (var 0) (sh N) :: E.map Fm.shift
  let i : PTm (n+2) := var 1
  let j : PTm (n+2) := var 0
  have hs : Δ ⊢[PRAAx] entryDistances (sh A) (sh C) (sh N) (sh P) (sh Q) := by
    have h1 : E ⊢[PRAAx] entryDistances (Syn.shift A) (Syn.shift C) (Syn.shift N) (Syn.shift P) (Syn.shift Q) := by
      simpa only [E, Fm.shift, Syn.shift, GaussianCharacteristicFactorBounds.subst_entryDistances] using h.shift.wk
    simpa only [Δ, sh, Fm.shift, Syn.shift, GaussianCharacteristicFactorBounds.subst_entryDistances] using h1.shift.wk
  have hi : Δ ⊢[PRAAx] lt i (sh N) := by
    simpa only [Δ, E, i, sh, Fm.shift, Syn.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one] using
      (Prf.hyp0 : E ⊢[PRAAx] lt (var 0) (Syn.shift N)).shift.wk
  have den : E ⊢[PRAAx] le one (Syn.shift Q) := (Order.shift_one_le hQ).wk
  have old := negative_distance _ _ _ _ (Order.shift_one_le den).wk
    (entry_distance_at (sh A) (sh C) (sh N) (sh P) (sh Q) i j hs hi Prf.hyp0)
  simpa only [Δ, E, sh, i, j, Syn.shift, subst_sample, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Fin.succ_zero_eq_one] using
    distance_congr (negative_entry (sh A) (sh N) i j hi Prf.hyp0).eqSymm
      (negative_entry (sh C) (sh N) i j hi Prf.hyp0).eqSymm (.eqRefl _) (.eqRefl _) old

/-- Perturbing each original square-matrix entry by at most `P/Q` gives the
computed uniform bound on the exact scalar determinants. -/
theorem determinant_distance (A C N B P Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (ha : Γ ⊢[PRAAx] entryBounds A N B) (hc : Γ ⊢[PRAAx] entryBounds C N B)
    (hd : Γ ⊢[PRAAx] entryDistances A C N P Q) :
    Γ ⊢[PRAAx] distanceBounded (scalarDet A N) (scalarDet C N) (sensitivity N B*P) Q := by
  let U := sample entryF N zero A
  let V := sample entryF N zero C
  let matrix : Γ ⊢[PRAAx] GaussianCharacteristicFactorBounds.input U V N B P Q :=
    .andI (sample_shape _ _ _ _) (.andI (sample_shape _ _ _ _) (.andI (negative_bounds A N B ha)
      (.andI (negative_bounds C N B hc) (.andI hQ (negative_distances A C N P Q hQ hd)))))
  exact distance_congr (characteristic_constant A N zero) (characteristic_constant C N zero) (.eqRefl _) (.eqRefl _)
    (returned_coefficient_error U V N B P Q N matrix (le_refl N))

end LeanProofs.IPRA.Analysis.GaussianScalarDeterminantVariation
