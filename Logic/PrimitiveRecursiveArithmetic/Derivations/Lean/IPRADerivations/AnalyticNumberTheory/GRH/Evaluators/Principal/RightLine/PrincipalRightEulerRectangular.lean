import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightEulerHyperbola
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCommonRowError
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedGaussianHyperbolaTail

/-! The finite principal Euler sum times the literal principal Dirichlet prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightEulerRectangular

open_ipra
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open LeanProofs.IPRA.Analysis
open CorrectedCharacterScheduledTail (body_at subst_tableData)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum)
open PrincipalRightEulerCutoff (data subst_data cutoffDerivative dirichlet_row_bound rowBudget)
open PrincipalRightEulerHyperbola (eulerBody euler_body_at dirichletBody dirichlet_body_at cutoffProduct
  hyperbolic_product_at_cutoff_clock)
open PrincipalRightPrimePowerConvolution (dirichletRow)
open PrincipalTaylorCommonHead (unitTable unit_table_at subst_unitTable)
open PrincipalTaylorCommonRowError (rawHead)
open RetainedBoundedSquareSummation (squareRows)
open RetainedEulerCutoffClock (cutoffClock)
open RetainedEulerWeightedProduct (logWeight)
open RetainedGaussianHyperbolaTail (rectangularProduct rectangular_at_hyperbola)
open RetainedPrimePowerConvolution (log_weight_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The principal prime-power sum supported on the literal positive indices up to X. -/
def eulerHead (q l K p tpos tneg den X : PTm n) : PTm n :=
  sum (shiftBody eulerBody) X (data q l K p tpos tneg den)

def originalProduct (q l K p tpos tneg den X : PTm n) : PTm n :=
  qmul (eulerHead q l K p tpos tneg den X) (rawHead X q K p two one tpos tneg den)

theorem dirichlet_head_read (q l K p tpos tneg den X : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] sum (shiftBody dirichletBody) X (data q l K p tpos tneg den) ≐
      rawHead X q K p two one tpos tneg den := by
  unfold rawHead
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simp only [Syn.shift,subst_tableData,subst_unitTable,subst_data,two,one,PTm.subst_succ,PTm.subst_zero]
  rw [inst2_shiftBody]
  let s (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (s X) :: Γ.map Fm.shift
  have qPos := Common.pos_of_one_le ((Order.shift_one_le hq).wk (ψ := lt i (s X)))
  have read := (body_at (Γ := Δ) (unitTable (s q)) (s q) (s K) (s p) two one (s tpos) (s tneg) (s den) i).eqTrans
    (qmul_congr (unit_table_at (s q) (succ i) qPos) (.eqRefl _))
  exact (dirichlet_body_at (Γ := Δ) (s q) (s l) (s K) (s p) (s tpos) (s tneg) (s den) (succ i)).eqTrans read.eqSymm

private theorem euler_row_bound (q l K p tpos tneg den m B : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hden : Γ ⊢[PRAAx] le one den) (hB : Γ ⊢[PRAAx] le m (unit B)) :
    Γ ⊢[PRAAx] bounded (qmul (logWeight l m) (dirichletRow q K p tpos tneg den m))
      (num 17*B) (num 16*pw m two) := by
  let D := num 16*pw m two
  have posD : Γ ⊢[PRAAx] le one D :=
    positive_product _ _ (Common.one_le_succ (num 15)) (pw_one_le hm two)
  exact bound_congr (.eqRefl _) (mul_comm B (num 17)) (.eqRefl _)
    (bounded_product_one_left posD (log_weight_bound l m B hB)
      (dirichlet_row_bound q K p tpos tneg den m hm hp hden))

private theorem euler_rows (q l K p tpos tneg den X B : PTm n)
    (hp : Γ ⊢[PRAAx] le (num 7) p) (hden : Γ ⊢[PRAAx] le one den) (hB : Γ ⊢[PRAAx] le X (unit B)) :
    Γ ⊢[PRAAx] squareRows (shiftBody eulerBody) zero X (num 17*B) (num 16) (data q l K p tpos tneg den) := by
  refine .allI (.impI ?_)
  simp only [Syn.shift,subst_data,PTm.subst_mul,PTm.subst_num,PTm.subst_zero]
  rw [inst2_shiftBody]
  let s (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := Γ.map Fm.shift
  let Δ' := lt i (s X) :: Δ
  have hp' : Δ ⊢[PRAAx] le (num 7) (s p) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using hp.shift
  have hd' : Δ ⊢[PRAAx] le one (s den) := Order.shift_one_le hden
  have hB' : Δ ⊢[PRAAx] le (s X) (unit (s B)) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,subst_unit] using hB.shift
  have read := euler_body_at (Γ := Δ') (s q) (s l) (s K) (s p) (s tpos) (s tneg) (s den) (succ i)
  have idx := congrSucc (zero_add (Γ := Δ') i).eqSymm
  have pow := (Common.pw_two (Γ := Δ') (succ i)).eqTrans (congrMul idx idx)
  exact bound_congr read.eqSymm (.eqRefl _) (congrMul (.eqRefl _) pow)
    (euler_row_bound (s q) (s l) (s K) (s p) (s tpos) (s tneg) (s den) (succ i) (s B)
      (Common.one_le_succ _) hp'.wk hd'.wk (le_trans Prf.hyp0 hB'.wk))

private theorem dirichlet_rows (q l K p tpos tneg den X : PTm n)
    (hp : Γ ⊢[PRAAx] le (num 7) p) (hden : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] squareRows (shiftBody dirichletBody) zero X (num 17) (num 16) (data q l K p tpos tneg den) := by
  refine .allI (.impI ?_)
  simp only [Syn.shift,subst_data,PTm.subst_zero,PTm.subst_num]
  rw [inst2_shiftBody]
  let s (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := Γ.map Fm.shift
  let Δ' := lt i (s X) :: Δ
  have hp' : Δ ⊢[PRAAx] le (num 7) (s p) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using hp.shift
  have hd' : Δ ⊢[PRAAx] le one (s den) := Order.shift_one_le hden
  have read := dirichlet_body_at (Γ := Δ') (s q) (s l) (s K) (s p) (s tpos) (s tneg) (s den) (succ i)
  have idx := congrSucc (zero_add (Γ := Δ') i).eqSymm
  have pow := (Common.pw_two (Γ := Δ') (succ i)).eqTrans (congrMul idx idx)
  exact bound_congr read.eqSymm (.eqRefl _) (congrMul (.eqRefl _) pow)
    (dirichlet_row_bound (s q) (s K) (s p) (s tpos) (s tneg) (s den) (succ i)
      (Common.one_le_succ _) hp'.wk hd'.wk)

/-- A reciprocal-square bound on the actual prime-power Euler head. -/
theorem euler_head_bound (q l K p tpos tneg den X B : PTm n)
    (hX : Γ ⊢[PRAAx] le one X) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hden : Γ ⊢[PRAAx] le one den) (hB : Γ ⊢[PRAAx] le X (unit B)) :
    Γ ⊢[PRAAx] bounded (eulerHead q l K p tpos tneg den X) (num 34*B) (num 16) :=
  bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (RetainedBoundedSquareSummation.prefix_bound (shiftBody eulerBody) X (num 17*B) (num 16)
      (data q l K p tpos tneg den) hX (Common.one_le_succ (num 15))
      (euler_rows q l K p tpos tneg den X B hp hden hB))

theorem original_product_at_hyperbola (q l K p tpos tneg den X Y B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le (num 7) p) (hden : Γ ⊢[PRAAx] le one den)
    (hB : Γ ⊢[PRAAx] le X (unit B)) (hY : Γ ⊢[PRAAx] le one Y) (hYY : Γ ⊢[PRAAx] le (Y*Y) X) :
    Γ ⊢[PRAAx] distanceBounded (originalProduct q l K p tpos tneg den X)
      (cutoffProduct q l K p tpos tneg den X) (num 867*B) (num 256*Y) := by
  let x := data q l K p tpos tneg den
  have e : Γ ⊢[PRAAx] rectangularProduct eulerBody dirichletBody X x ≐ originalProduct q l K p tpos tneg den X :=
    qmul_congr (.eqRefl _) (dirichlet_head_read q l K p tpos tneg den X hq)
  have h16 := Common.one_le_succ (Γ := Γ) (num 15)
  exact distance_congr e (.eqRefl _) (by ipra_ring) (by ipra_ring)
    (rectangular_at_hyperbola eulerBody dirichletBody X x Y (num 17*B) (num 17) (num 16) (num 16)
      h16 h16 (euler_rows q l K p tpos tneg den X B hp hden hB)
      (dirichlet_rows q l K p tpos tneg den X hp hden) hY hYY)

/-- The finite prime-power sum times the literal principal prefix approximates its log-weighted head. -/
theorem original_product_at_cutoff_clock (q l floor p tpos tneg den X Y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le (num 7) p) (hden : Γ ⊢[PRAAx] le one den)
    (hY : Γ ⊢[PRAAx] le one Y) (hYY : Γ ⊢[PRAAx] le (Y*Y) X) :
    let K := cutoffClock X floor p tpos tneg den
    let B := binaryLength X
    Γ ⊢[PRAAx] distanceBounded (originalProduct q l K p tpos tneg den X)
      (cutoffDerivative q l K p tpos tneg den X)
      ((num 867*B)*(unit p*unit l)+(X*rowBudget X B l p)*(num 256*Y))
      ((num 256*Y)*(unit p*unit l)) := by
  let K := cutoffClock X floor p tpos tneg den
  let B := binaryLength X
  have hB := (binary_length_correct (Γ := Γ) X).andE₁
  have hU := positive_product _ _ (unit_positive (Γ := Γ) p) (unit_positive l)
  have hV := positive_product _ _ (Common.one_le_succ (num 255)) hY
  exact GaussianReconstructionRoots.distance_triangle _ _ _ _ _ _ _ hV hU
    (original_product_at_hyperbola q l K p tpos tneg den X Y B hq hp hden hB hY hYY)
    (hyperbolic_product_at_cutoff_clock q l floor p tpos tneg den X hq hp hden)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightEulerRectangular
