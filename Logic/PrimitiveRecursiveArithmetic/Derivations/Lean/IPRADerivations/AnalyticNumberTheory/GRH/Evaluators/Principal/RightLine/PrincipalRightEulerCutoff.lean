import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightPrimePowerConvolution
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedEulerCutoffClock

/-! # The principal prime-power convolution on a common finite cutoff -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightEulerCutoff

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack projections projections_pack subst_pack)
open ComplexPhase (logSample subst_logSample)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_one unit unit_positive subst_unit)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bounded_product_one_left)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRootSchedule (binaryLength binary_length_correct)
open PrincipalRightPrimePowerConvolution
  (convolution convolution_estimate dirichletRow subst_convolution subst_dirichletRow)
open PrincipalTaylorCommonHead (unitSample)
open RawCharacterRightStripTail (weighted_phase_square_bound)
open RetainedEulerCutoffClock (cutoffClock cutoff_clock_valid)
open RetainedEulerDerivativeCoefficient (weighted_logarithm_error_of_bound)
open RetainedEulerSummedConvolution (cutoffClocks)
open RetainedPrimePowerConvolution (clocks)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem dirichlet_row_bound (q K p tpos tneg den m : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hp : Γ ⊢[PRAAx] le (num 7) p) (hden : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] bounded (dirichletRow q K p tpos tneg den m) (num 17) (num 16*pw m two) := by
  let P := pw m two
  have hP : Γ ⊢[PRAAx] le one P := pw_one_le hm two
  have h64 : Γ ⊢[PRAAx] le one (num 64) := Common.one_le_succ (num 63)
  have phase := weighted_phase_square_bound K p m two one tpos tneg den hp hm (le_refl one)
    (le_congr (Common.mul_one_right two).eqSymm (.eqRefl _) (le_refl two)) hden
  have hu : Γ ⊢[PRAAx] bounded (unitSample q m) one one :=
    bounded_radius_mono_one (Common.eqb_le_one _ _) (radius_bounded _ _ (le_refl one))
  have bound := bounded_product_one_left (positive_product _ _ hP h64) hu phase
  have price : Γ ⊢[PRAAx] le ((one*num 65)*(num 16*P)) (num 17*(P*num 64)) := by
    have e : Γ ⊢[PRAAx] le (num 65*num 16) (num 17*num 64) :=
      le_of_eq_add (d := num 48) (by ipra_ring)
    exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right P e)
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hP h64)
    (positive_product _ _ (Common.one_le_succ (num 15)) hP) price bound

def data (q l K p tpos tneg den : PTm n) : PTm n := pack ![q,l,K,p,tpos,tneg,den]

private def field (j : Fin 7) (x : PTm n) : PTm n := at1 (projections 7 j) x

private theorem subst_field {r : ℕ} (j : Fin 7) (σ : Fin n → PTm r) (x : PTm n) :
    Syn.subst σ (field j x) = field j (Syn.subst σ x) := at1_subst _ _ _

def convolutionBody : PTm 2 :=
  let x := var 1
  convolution (field 0 x) (field 1 x) (field 2 x) (field 3 x)
    (field 4 x) (field 5 x) (field 6 x) (succ (var 0))

def derivativeBody : PTm 2 :=
  let x := var 1
  let i := succ (var 0)
  qmul (dirichletRow (field 0 x) (field 2 x) (field 3 x) (field 4 x) (field 5 x) (field 6 x) i)
    (logSample (field 1 x) i)

ipra_subst data [subst_pack]

theorem convolution_body_at (q l K p tpos tneg den i : PTm n) :
    Γ ⊢[PRAAx] inst2 convolutionBody i (data q l K p tpos tneg den) ≐
      convolution q l K p tpos tneg den (succ i) := by
  let xs : Fin 7 → PTm n := ![q,l,K,p,tpos,tneg,den]
  let x := data q l K p tpos tneg den
  have get (j : Fin 7) : Γ ⊢[PRAAx] field j x ≐ xs j := projections_pack xs j
  simp only [convolutionBody,inst2,subst_convolution,subst_field,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,PTm.subst_succ]
  have e : Γ ⊢[PRAAx] convolution (field 0 x) (field 1 x) (field 2 x) (field 3 x) (field 4 x)
      (field 5 x) (field 6 x) (succ i) ≐ convolution (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) (succ i) := by
    ipra_congr (convolution (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
      with [get 0,get 1,get 2,get 3,get 4,get 5,get 6,.eqRefl _]
  simpa [xs] using e

theorem derivative_body_at (q l K p tpos tneg den i : PTm n) :
    Γ ⊢[PRAAx] inst2 derivativeBody i (data q l K p tpos tneg den) ≐
      qmul (dirichletRow q K p tpos tneg den (succ i)) (logSample l (succ i)) := by
  let xs : Fin 7 → PTm n := ![q,l,K,p,tpos,tneg,den]
  let x := data q l K p tpos tneg den
  have get (j : Fin 7) : Γ ⊢[PRAAx] field j x ≐ xs j := projections_pack xs j
  simp only [derivativeBody,inst2,GaussianRationalHorner.subst_qmul,subst_dirichletRow,subst_logSample,
    subst_field,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,PTm.subst_succ]
  have e : Γ ⊢[PRAAx] qmul (dirichletRow (field 0 x) (field 2 x) (field 3 x) (field 4 x)
      (field 5 x) (field 6 x) (succ i)) (logSample (field 1 x) (succ i)) ≐
      qmul (dirichletRow (xs 0) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) (succ i)) (logSample (xs 1) (succ i)) := by
    ipra_congr (qmul (dirichletRow (var 0) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7))
      (logSample (var 1) (var 7)) : PTm 8) with [get 0,get 1,get 2,get 3,get 4,get 5,get 6,.eqRefl _]
  simpa [xs] using e

def cutoffConvolution (q l K p tpos tneg den X : PTm n) : PTm n :=
  sum convolutionBody X (data q l K p tpos tneg den)

def cutoffDerivative (q l K p tpos tneg den X : PTm n) : PTm n :=
  sum derivativeBody X (data q l K p tpos tneg den)

def rowBudget (X B l p : PTm n) : PTm n :=
  (succ X*(B*num 316))*unit l+num 9*unit p

ipra_subst rowBudget [subst_unit,PTm.subst_succ,PTm.subst_num]

private theorem derivative_coefficient (q l K p tpos tneg den X B i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le (num 7) p) (hden : Γ ⊢[PRAAx] le one den)
    (hK : Γ ⊢[PRAAx] clocks (succ i) K p tpos tneg den)
    (hi : Γ ⊢[PRAAx] lt i X) (hB : Γ ⊢[PRAAx] le X (unit B)) :
    Γ ⊢[PRAAx] distanceBounded (convolution q l K p tpos tneg den (succ i))
      (qmul (dirichletRow q K p tpos tneg den (succ i)) (logSample l (succ i)))
      (rowBudget X B l p) (unit p*unit l) := by
  have hp' := unit_positive (Γ := Γ) p
  have hl := unit_positive (Γ := Γ) l
  have hm : Γ ⊢[PRAAx] le one (succ i) := Common.one_le_succ i
  have hle : Γ ⊢[PRAAx] le (succ (succ i)) (succ X) := Order.succ_le_succ hi
  have pay := Common.add_le_add (mul_le_mul_right (unit l) (mul_le_mul_right (B*num 316) hle))
    (le_refl (num 9*unit p))
  exact distance_radius_mono_same (positive_product _ _ hp' hl) pay
    (GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hp' hl
      (convolution_estimate q l K p tpos tneg den (succ i) B hq hm hden hK (le_trans hi hB))
      (weighted_logarithm_error_of_bound _ l (succ i) hm (dirichlet_row_bound q K p tpos tneg den (succ i) hm hp hden)))

theorem summed_convolution (q l K p tpos tneg den X B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le (num 7) p) (hden : Γ ⊢[PRAAx] le one den)
    (hK : Γ ⊢[PRAAx] cutoffClocks X K p tpos tneg den) (hB : Γ ⊢[PRAAx] le X (unit B)) :
    Γ ⊢[PRAAx] distanceBounded (cutoffConvolution q l K p tpos tneg den X)
      (cutoffDerivative q l K p tpos tneg den X) (X*rowBudget X B l p) (unit p*unit l) := by
  let x := data q l K p tpos tneg den
  refine sum_distance convolutionBody derivativeBody X x x (rowBudget X B l p) (unit p*unit l)
    (positive_product _ _ (unit_positive p) (unit_positive l)) (.allI (.impI ?_))
  simp only [x,Syn.shift,subst_data,subst_rowBudget,subst_unit,PTm.subst_mul]
  let s (u : PTm n) := Syn.shift u
  let Δ := Γ.map Fm.shift
  let i : PTm (n+1) := var 0
  let Δ' := lt i (s X) :: Δ
  have hq' : Δ ⊢[PRAAx] le one (s q) := Order.shift_one_le hq
  have hp' : Δ ⊢[PRAAx] le (num 7) (s p) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using hp.shift
  have hden' : Δ ⊢[PRAAx] le one (s den) := Order.shift_one_le hden
  have hB' : Δ ⊢[PRAAx] le (s X) (unit (s B)) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,subst_unit] using hB.shift
  have cert : Δ' ⊢[PRAAx] clocks (succ i) (s K) (s p) (s tpos) (s tneg) (s den) :=
    Prf.impE hK.allOpen.wk Prf.hyp0
  have near := derivative_coefficient (s q) (s l) (s K) (s p) (s tpos) (s tneg) (s den)
    (s X) (s B) i hq'.wk hp'.wk hden'.wk cert Prf.hyp0 hB'.wk
  have first := convolution_body_at (Γ := Δ') (s q) (s l) (s K) (s p) (s tpos) (s tneg) (s den) i
  have second := derivative_body_at (Γ := Δ') (s q) (s l) (s K) (s p) (s tpos) (s tneg) (s den) i
  exact distance_congr first.eqSymm second.eqSymm (.eqRefl _) (.eqRefl _) near

/-- One computed clock pays every principal Dirichlet and prime-power row through the literal cutoff. -/
theorem summed_at_cutoff_clock (q l floor p tpos tneg den X : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le (num 7) p) (hden : Γ ⊢[PRAAx] le one den) :
    let K := cutoffClock X floor p tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (cutoffConvolution q l K p tpos tneg den X)
      (cutoffDerivative q l K p tpos tneg den X) (X*rowBudget X (binaryLength X) l p) (unit p*unit l) :=
  summed_convolution q l _ p tpos tneg den X _ hq hp hden
    (cutoff_clock_valid X floor p tpos tneg den) (binary_length_correct X).andE₁

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightEulerCutoff
