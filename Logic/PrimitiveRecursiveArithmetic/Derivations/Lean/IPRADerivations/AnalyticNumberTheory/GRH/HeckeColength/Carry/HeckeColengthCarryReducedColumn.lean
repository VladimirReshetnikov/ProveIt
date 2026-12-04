import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCarryScale
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthNormalizedColumn

/-!
# Read the full reduced column after the original carrying step
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryReducedColumn

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryScale (scaledCarryTable subst_scaledCarryTable scaled_carry_coordinate_reduced)
open HeckeColengthNormalizedColumn (divisibleSourceColumn)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPivotMatrix (sourceColumn subst_sourceColumn source_column_at)
open HeckeColengthPivotSelection (choosePivot subst_choosePivot)

set_option autoImplicit false
set_option maxHeartbeats 500000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- Every column of the complete carrying table has the reduced
coordinates required by the next pivot search. -/
theorem scaled_carry_source_column_reduced (P C A a n c j : PTm k)
    (hq : Γ ⊢[PRAAx] le one (modulus P)) (hj : Γ ⊢[PRAAx] lt j n) :
    let p := choosePivot P C (sourceColumn A n c) n
    let B := scaledCarryTable P C A a n c
    (Γ ⊢[PRAAx] lt p n) →
    (Γ ⊢[PRAAx] divisibleSourceColumn (modulus P) (width P) one (sourceColumn B n j) n) := by
  intro p B hp
  refine .allI (.impI (.allI (.impI ?_)))
  let P' := Syn.shift (Syn.shift P)
  let C' := Syn.shift (Syn.shift C)
  let A' := Syn.shift (Syn.shift A)
  let a' := Syn.shift (Syn.shift a)
  let n' := Syn.shift (Syn.shift n)
  let c' := Syn.shift (Syn.shift c)
  let j' := Syn.shift (Syn.shift j)
  let p' := choosePivot P' C' (sourceColumn A' n' c') n'
  let B' := scaledCarryTable P' C' A' a' n' c'
  let i : PTm (k+2) := var 1
  let l : PTm (k+2) := var 0
  let Δ := lt l (Syn.shift (Syn.shift (width P))) :: (lt (var 0) (Syn.shift n) :: Γ.map Fm.shift).map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i n' := by
    have raw : Δ ⊢[PRAAx] (lt (var 0) (Syn.shift n)).shift := Prf.hyp0.wk
    simpa only [i, n', Fm.shift, Syn.shift, subst_lt, Syn.subst_var, Fin.succ_zero_eq_one] using raw
  have hl : Δ ⊢[PRAAx] lt l (width P') := by
    simpa only [Δ, l, P', Syn.shift, width, subst_fstT, subst_sndT] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt l (Syn.shift (Syn.shift (width P))))
  have hj' : Δ ⊢[PRAAx] lt j' n' := by
    simpa only [Δ, List.map_cons, j', n'] using (Order.shift_lt (Order.shift_lt hj)).wk.wk
  have hq' : Δ ⊢[PRAAx] le one (modulus P') := by
    simpa only [Δ, List.map_cons, P', Syn.shift, modulus, subst_fstT, subst_sndT] using
      (Order.shift_one_le (Order.shift_one_le hq)).wk.wk
  have hp' : Δ ⊢[PRAAx] lt p' n' := by
    simpa only [Δ, List.map_cons, n', p', P', C', A', c', p, Syn.shift, subst_choosePivot, subst_sourceColumn] using (Order.shift_lt (Order.shift_lt hp)).wk.wk
  let X := entry (entry (sourceColumn B' n' j') i) l
  have read : Δ ⊢[PRAAx] X ≐ entry (cell B' i j') l :=
    entry_congr (source_column_at B' n' j' i hi) (.eqRefl l)
  have bound := lt_congr read.eqSymm (.eqRefl _)
    (scaled_carry_coordinate_reduced P' C' A' a' n' c' i j' l hq' hi hj' hl hp')
  simpa only [Δ, X, i, l, P', C', A', a', n', c', j', p', B', p, B, Syn.shift,
    subst_entry, subst_sourceColumn, subst_scaledCarryTable, subst_choosePivot,
    modulus, width, subst_fstT, subst_sndT, Syn.subst_var, Fin.succ_zero_eq_one, one,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using
      Prf.andI bound (rem_one X)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryReducedColumn
