import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedEulerSummedConvolution

/-! A common primitive-recursive clock for all the original divisor
comparisons through a finite Euler cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedEulerCutoffClock

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open GaussianRationalMetric (distanceBounded)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength binary_length_correct)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RetainedPrimePowerConvolution (clocks)
open RetainedPrimePowerConvolutionClock (computedClock subst_computedClock computed_clock_valid)
open RetainedEulerSummedConvolution (cutoffClocks cutoffConvolution cutoffDerivative rowBudget summed_convolution)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def data (p tpos tneg den : PTm n) : PTm n := pack ![p,tpos,tneg,den]

ipra_subst data [subst_pack]

private def field (j : Fin 4) (x : PTm n) : PTm n := at1 (projections 4 j) x

private theorem subst_field {r : ℕ} (j : Fin 4) (σ : Fin n → PTm r) (x : PTm n) :
    Syn.subst σ (field j x) = field j (Syn.subst σ x) := at1_subst _ _ _

private def clockBody : PTm 2 :=
  let x := var 1
  computedClock (field 0 x) (succ (var 0)) (field 1 x) (field 2 x) (field 3 x)

private theorem clock_body_at (p tpos tneg den i : PTm n) :
    Γ ⊢[PRAAx] inst2 clockBody i (data p tpos tneg den) ≐ computedClock p (succ i) tpos tneg den := by
  let xs : Fin 4 → PTm n := ![p,tpos,tneg,den]
  let x := data p tpos tneg den
  have get (j : Fin 4) : Γ ⊢[PRAAx] field j x ≐ xs j := projections_pack xs j
  simp only [clockBody,inst2,subst_computedClock,subst_field,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,ConciseIPRA.PTm.subst_succ]
  have eq : Γ ⊢[PRAAx] computedClock (field 0 x) (succ i) (field 1 x) (field 2 x) (field 3 x) ≐
      computedClock (xs 0) (succ i) (xs 1) (xs 2) (xs 3) := by
    ipra_congr (computedClock (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [get 0,.eqRefl _,get 1,get 2,get 3] using [subst_computedClock]
  simpa [xs] using eq

/-- One clock accepts the entire finite interval and any previously
paid observation floor. -/
def cutoffClock (X floor p tpos tneg den : PTm n) : PTm n :=
  floor+ap2 (sumF clockBody) X (data p tpos tneg den)

ipra_subst cutoffClock [subst_ap2,subst_data]

theorem clock_accepts_floor (X floor p tpos tneg den : PTm n) :
    Γ ⊢[PRAAx] le floor (cutoffClock X floor p tpos tneg den) := le_add_right _ _

theorem clock_accepts_row (X floor p tpos tneg den i : PTm n) (hi : Γ ⊢[PRAAx] lt i X) :
    Γ ⊢[PRAAx] le (computedClock p (succ i) tpos tneg den) (cutoffClock X floor p tpos tneg den) := by
  have bound := sum_term_le clockBody (x := data p tpos tneg den) hi
  exact le_trans (le_congr (clock_body_at p tpos tneg den i) (.eqRefl _) bound) (le_add_left _ _)

private theorem clocks_mono (m K L p tpos tneg den : PTm n)
    (h : Γ ⊢[PRAAx] clocks m K p tpos tneg den) (hKL : Γ ⊢[PRAAx] le K L) :
    Γ ⊢[PRAAx] clocks m L p tpos tneg den := by
  refine .allI (.impI ?_)
  exact le_trans (Prf.impE h.allOpen.wk Prf.hyp0) (Order.shift_le hKL).wk

theorem cutoff_clock_valid (X floor p tpos tneg den : PTm n) :
    Γ ⊢[PRAAx] cutoffClocks X (cutoffClock X floor p tpos tneg den) p tpos tneg den := by
  refine .allI (.impI ?_)
  simp only [Syn.shift,subst_cutoffClock]
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh X) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (sh X) := Prf.hyp0
  exact clocks_mono (succ i) _ _ (sh p) (sh tpos) (sh tneg) (sh den)
    (computed_clock_valid (sh p) (succ i) (sh tpos) (sh tneg) (sh den))
    (clock_accepts_row (sh X) (sh floor) (sh p) (sh tpos) (sh tneg) (sh den) i hi)

/-- Comparison of the original summed heads with both the divisor
clock and the dyadic size bound computed from the finite cutoff. -/
theorem summed_at_cutoff_clock (q ordinal c l floor p tpos tneg den X : PTm n)
    (source : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q ordinal c p den)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c) :
    let K := cutoffClock X floor p tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (cutoffConvolution q ordinal c l K p tpos tneg den X)
      (cutoffDerivative q ordinal c l K p tpos tneg den X)
      (X*rowBudget X (binaryLength X) l p) (unit p*unit l) :=
  summed_convolution q ordinal c l _ p tpos tneg den X (binaryLength X) source hc
    (cutoff_clock_valid X floor p tpos tneg den) (binary_length_correct X).andE₁

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedEulerCutoffClock
