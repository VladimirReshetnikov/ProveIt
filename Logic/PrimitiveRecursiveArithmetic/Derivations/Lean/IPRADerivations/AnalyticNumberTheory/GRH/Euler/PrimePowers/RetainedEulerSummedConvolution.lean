import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedEulerDerivativeCoefficient

/-! The finite right-edge Euler convolution and logarithm-weighted
Dirichlet head at one common observation clock. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedEulerSummedConvolution

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GeneratedExponentTables (count subst_count)
open ComplexPhase (logSample subst_logSample)
open ChangedLevelPrimeFactor (primeSample subst_primeSample sampleCost subst_sampleCost rowClock subst_rowClock)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open RetainedPrimePowerConvolution (convolution divisorLogSum clocks subst_clocks convolution_estimate)
open RetainedEulerDerivativeCoefficient (weighted_logarithm_error)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_convolution {r : ℕ} (σ : Fin n → PTm r) (q ordinal c l K p tpos tneg den m : PTm n) :
    Syn.subst σ (convolution q ordinal c l K p tpos tneg den m) =
      convolution (Syn.subst σ q) (Syn.subst σ ordinal) (Syn.subst σ c) (Syn.subst σ l)
        (Syn.subst σ K) (Syn.subst σ p) (Syn.subst σ tpos) (Syn.subst σ tneg) (Syn.subst σ den)
        (Syn.subst σ m) := by
  simp only [convolution,GaussianRationalFiniteSum.subst_sum,RetainedPrimePowerConvolution.subst_data,
    ConciseIPRA.PTm.subst_succ]

def data (q ordinal c l K p tpos tneg den : PTm n) : PTm n := pack ![q,ordinal,c,l,K,p,tpos,tneg,den]

ipra_subst data [subst_pack]

private def field (i : Fin 9) (x : PTm n) : PTm n := at1 (projections 9 i) x

private theorem subst_field {r : ℕ} (i : Fin 9) (σ : Fin n → PTm r) (x : PTm n) :
    Syn.subst σ (field i x) = field i (Syn.subst σ x) := at1_subst _ _ _

/-- The original convolution at positive dividend i+1. -/
def convolutionBody : PTm 2 :=
  let x := var 1
  convolution (field 0 x) (field 1 x) (field 2 x) (field 3 x) (field 4 x) (field 5 x)
    (field 6 x) (field 7 x) (field 8 x) (succ (var 0))

/-- The positive logarithm-weighted Dirichlet observation at i+1. -/
def derivativeBody : PTm 2 :=
  let x := var 1
  let m := succ (var 0)
  qmul (primeSample (field 0 x) (field 1 x) (field 2 x) (field 4 x) (field 5 x) m two one
    (field 6 x) (field 7 x) (field 8 x)) (logSample (field 3 x) m)

theorem convolution_body_at (q ordinal c l K p tpos tneg den i : PTm n) :
    Γ ⊢[PRAAx] inst2 convolutionBody i (data q ordinal c l K p tpos tneg den) ≐
      convolution q ordinal c l K p tpos tneg den (succ i) := by
  let xs : Fin 9 → PTm n := ![q,ordinal,c,l,K,p,tpos,tneg,den]
  let x := data q ordinal c l K p tpos tneg den
  have get (j : Fin 9) : Γ ⊢[PRAAx] field j x ≐ xs j := projections_pack xs j
  simp only [convolutionBody,inst2,subst_convolution,subst_field,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,ConciseIPRA.PTm.subst_succ]
  have h : Γ ⊢[PRAAx] convolution (field 0 x) (field 1 x) (field 2 x) (field 3 x) (field 4 x)
      (field 5 x) (field 6 x) (field 7 x) (field 8 x) (succ i) ≐
      convolution (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) (xs 7) (xs 8) (succ i) := by
    ipra_congr (convolution (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)
      (var 9) : PTm 10) with [get 0,get 1,get 2,get 3,get 4,get 5,get 6,get 7,get 8,.eqRefl _]
      using [subst_convolution]
  simpa [xs] using h

theorem derivative_body_at (q ordinal c l K p tpos tneg den i : PTm n) :
    Γ ⊢[PRAAx] inst2 derivativeBody i (data q ordinal c l K p tpos tneg den) ≐
      qmul (primeSample q ordinal c K p (succ i) two one tpos tneg den) (logSample l (succ i)) := by
  let xs : Fin 9 → PTm n := ![q,ordinal,c,l,K,p,tpos,tneg,den]
  let x := data q ordinal c l K p tpos tneg den
  have get (j : Fin 9) : Γ ⊢[PRAAx] field j x ≐ xs j := projections_pack xs j
  simp only [derivativeBody,inst2,GaussianRationalHorner.subst_qmul,subst_primeSample,subst_logSample,
    subst_field,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,two,one,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
  have h : Γ ⊢[PRAAx] qmul (primeSample (field 0 x) (field 1 x) (field 2 x) (field 4 x) (field 5 x)
      (succ i) two one (field 6 x) (field 7 x) (field 8 x)) (logSample (field 3 x) (succ i)) ≐
      qmul (primeSample (xs 0) (xs 1) (xs 2) (xs 4) (xs 5) (succ i) two one (xs 6) (xs 7) (xs 8))
        (logSample (xs 3) (succ i)) := by
    apply GaussianRationalSyntheticDivision.qmul_congr
    · ipra_congr (primeSample (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) two one (var 6) (var 7)
        (var 8) : PTm 9) with [get 0,get 1,get 2,get 4,get 5,.eqRefl _,get 6,get 7,get 8]
        using [subst_primeSample,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
    · ipra_congr (logSample (var 0) (var 1) : PTm 2) with [get 3,.eqRefl _] using [subst_logSample]
  simpa [xs] using h

def cutoffConvolution (q ordinal c l K p tpos tneg den X : PTm n) : PTm n :=
  sum convolutionBody X (data q ordinal c l K p tpos tneg den)

def cutoffDerivative (q ordinal c l K p tpos tneg den X : PTm n) : PTm n :=
  sum derivativeBody X (data q ordinal c l K p tpos tneg den)

def cutoffClocks (X K p tpos tneg den : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift X) ⟶ clocks (succ (var 0)) (Syn.shift K) (Syn.shift p)
    (Syn.shift tpos) (Syn.shift tneg) (Syn.shift den))

ipra_subst cutoffClocks [subst_clocks,Syn.subst_shift,Syn.shift_subst,ConciseIPRA.PTm.subst_succ]

def rowBudget (X B l p : PTm n) : PTm n :=
  (succ X*(B*sampleCost))*unit l+num 9*unit p

ipra_subst rowBudget [subst_sampleCost,subst_unit,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

private theorem one_derivative_row (q ordinal c l K p tpos tneg den X B i : PTm n)
    (source : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q ordinal c p den)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c) (hK : Γ ⊢[PRAAx] clocks (succ i) K p tpos tneg den)
    (hi : Γ ⊢[PRAAx] lt i X) (hB : Γ ⊢[PRAAx] le X (unit B)) :
    Γ ⊢[PRAAx] distanceBounded (convolution q ordinal c l K p tpos tneg den (succ i))
      (qmul (primeSample q ordinal c K p (succ i) two one tpos tneg den) (logSample l (succ i)))
      (rowBudget X B l p) (unit p*unit l) := by
  have hp := unit_positive (Γ := Γ) p
  have hl := unit_positive (Γ := Γ) l
  have e := source.andE₂
  have hle : Γ ⊢[PRAAx] le (succ (succ i)) (succ X) := Order.succ_le_succ hi
  have numBound := Common.add_le_add (mul_le_mul_right (unit l) (mul_le_mul_right (B*sampleCost) hle))
    (le_refl (num 9*unit p))
  exact distance_radius_mono_same (positive_product _ _ hp hl) numBound
    (GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hp hl
      (convolution_estimate q ordinal c l K p tpos tneg den (succ i) B source.andE₁ e.andE₁
        (Common.one_le_succ _) e.andE₂.andE₂.andE₂ hc hK (le_trans hi hB))
      (weighted_logarithm_error q ordinal c l K p tpos tneg den (succ i) source.andE₁ e.andE₁
        (Common.one_le_succ _) e.andE₂.andE₂.andE₂ e.andE₂.andE₁ e.andE₂.andE₂.andE₁))

/-- Sum the original coefficient comparisons from 1 to X on one common clock. -/
theorem summed_convolution (q ordinal c l K p tpos tneg den X B : PTm n)
    (source : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q ordinal c p den)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c)
    (hK : Γ ⊢[PRAAx] cutoffClocks X K p tpos tneg den)
    (hB : Γ ⊢[PRAAx] le X (unit B)) :
    Γ ⊢[PRAAx] distanceBounded (cutoffConvolution q ordinal c l K p tpos tneg den X)
      (cutoffDerivative q ordinal c l K p tpos tneg den X)
      (X*rowBudget X B l p) (unit p*unit l) := by
  let x := data q ordinal c l K p tpos tneg den
  have rows : Γ ⊢[PRAAx] termsDistance convolutionBody derivativeBody X x x (rowBudget X B l p) (unit p*unit l) := by
    refine .allI (.impI ?_)
    simp only [x,Syn.shift,subst_data,subst_rowBudget,subst_unit,LeanProofs.IPRA.PTm.subst_mul]
    let sh (u : PTm n) := Syn.shift u
    let Δ := Γ.map Fm.shift
    let i : PTm (n+1) := var 0
    let Κ := lt i (sh X) :: Δ
    have source' : Δ ⊢[PRAAx] RetainedPrimePowerEulerLine.source (sh q) (sh ordinal) (sh c) (sh p) (sh den) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,RetainedPrimePowerEulerLine.subst_source] using source.shift
    have hc' : Δ ⊢[PRAAx] le (phasePrecisionFloor (sh p)) (sh c) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_phasePrecisionFloor] using hc.shift
    have hB' : Δ ⊢[PRAAx] le (sh X) (unit (sh B)) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_unit] using hB.shift
    have cert : Κ ⊢[PRAAx] clocks (succ i) (sh K) (sh p) (sh tpos) (sh tneg) (sh den) :=
      Prf.impE hK.allOpen.wk Prf.hyp0
    have near := one_derivative_row (sh q) (sh ordinal) (sh c) (sh l) (sh K) (sh p)
      (sh tpos) (sh tneg) (sh den) (sh X) (sh B) i source'.wk hc'.wk cert Prf.hyp0 hB'.wk
    have first := convolution_body_at (Γ := Κ) (sh q) (sh ordinal) (sh c) (sh l)
      (sh K) (sh p) (sh tpos) (sh tneg) (sh den) i
    have second := derivative_body_at (Γ := Κ) (sh q) (sh ordinal) (sh c) (sh l)
      (sh K) (sh p) (sh tpos) (sh tneg) (sh den) i
    exact distance_congr first.eqSymm second.eqSymm (.eqRefl _) (.eqRefl _) near
  exact sum_distance convolutionBody derivativeBody X x x (rowBudget X B l p) (unit p*unit l)
    (positive_product _ _ (unit_positive p) (unit_positive l)) rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedEulerSummedConvolution
