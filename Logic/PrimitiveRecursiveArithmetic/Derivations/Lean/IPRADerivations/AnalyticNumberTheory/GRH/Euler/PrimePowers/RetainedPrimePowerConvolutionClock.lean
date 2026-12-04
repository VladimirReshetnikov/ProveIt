import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedPrimePowerConvolution
import IPRADerivations.Core.SumLemmas

/-! A computed common precision for the literal finite prime-power convolution. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimePowerConvolutionClock

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength binary_length_correct)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open ChangedLevelPrimeFactor (primeSample rowClock subst_rowClock sampleCost)
open GeneratedExponentTables (count)
open RetainedPrimePowerConvolution
  (clocks convolution divisorLogSum convolution_estimate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (p m tpos tneg den : PTm n) : PTm n := pack ![p,m,tpos,tneg,den]

private def field (i : Fin 5) (x : PTm n) : PTm n := at1 (projections 5 i) x

private theorem subst_field {r : ℕ} (i : Fin 5) (σ : Fin n → PTm r) (x : PTm n) :
    Syn.subst σ (field i x) = field i (Syn.subst σ x) := at1_subst _ _ _

def body : PTm 2 :=
  let x := var 1
  let d := var 0
  rowClock (field 0 x) d (quo (field 1 x) d) two one (field 2 x) (field 3 x) (field 4 x)

ipra_subst data [subst_pack]

theorem body_at (p m tpos tneg den d : PTm n) :
    Γ ⊢[PRAAx] inst2 body d (data p m tpos tneg den) ≐ rowClock p d (quo m d) two one tpos tneg den := by
  let xs : Fin 5 → PTm n := ![p,m,tpos,tneg,den]
  let x := data p m tpos tneg den
  have get (j : Fin 5) : Γ ⊢[PRAAx] field j x ≐ xs j := projections_pack xs j
  simp only [body,inst2,subst_rowClock,subst_ap2,subst_field,two,one,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
  have exactRow : Γ ⊢[PRAAx] rowClock (field 0 x) d (quo (field 1 x) d) two one
      (field 2 x) (field 3 x) (field 4 x) ≐ rowClock (xs 0) d (quo (xs 1) d) two one (xs 2) (xs 3) (xs 4) := by
    ipra_congr (rowClock (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
      with [get 0,.eqRefl _,congrAp2 quoF (get 1) (.eqRefl _),.eqRefl _,.eqRefl _,get 2,get 3,get 4]
  simpa [xs] using exactRow

/-- Summing the original nonnegative individual precision requirements
gives a single primitive-recursive clock accepting every row. -/
def computedClock (p m tpos tneg den : PTm n) : PTm n :=
  ap2 (sumF body) (succ m) (data p m tpos tneg den)

ipra_subst computedClock [subst_data,subst_ap2]

theorem computed_clock_valid (p m tpos tneg den : PTm n) :
    Γ ⊢[PRAAx] clocks m (computedClock p m tpos tneg den) p tpos tneg den := by
  refine .allI (.impI ?_)
  simp only [Syn.shift,subst_computedClock]
  let sh (X : PTm n) := Syn.shift X
  let d : PTm (n+1) := var 0
  let Δ := lt d (succ (sh m)) :: Γ.map Fm.shift
  have hd : Δ ⊢[PRAAx] lt d (succ (sh m)) := Prf.hyp0
  have sumBound := sum_term_le body (x := data (sh p) (sh m) (sh tpos) (sh tneg) (sh den)) hd
  exact le_congr (body_at (sh p) (sh m) (sh tpos) (sh tneg) (sh den) d) (.eqRefl _) sumBound

/-- The original convolution estimate with its clocks and dyadic
coefficient budget computed from the dividend and the signed ordinate. -/
theorem convolution_at_computed_clock (q ordinal c l p tpos tneg den m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hi : Γ ⊢[PRAAx] lt ordinal (count q))
    (hm : Γ ⊢[PRAAx] le one m) (hD : Γ ⊢[PRAAx] le one den)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c) :
    let K := computedClock p m tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (convolution q ordinal c l K p tpos tneg den m)
      (qmul (primeSample q ordinal c K p m two one tpos tneg den) (divisorLogSum l m))
      (succ m*(binaryLength m*sampleCost)) (unit p) :=
  convolution_estimate q ordinal c l _ p tpos tneg den m (binaryLength m) hq hi hm hD hc
    (computed_clock_valid p m tpos tneg den) (binary_length_correct m).andE₁

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrimePowerConvolutionClock
