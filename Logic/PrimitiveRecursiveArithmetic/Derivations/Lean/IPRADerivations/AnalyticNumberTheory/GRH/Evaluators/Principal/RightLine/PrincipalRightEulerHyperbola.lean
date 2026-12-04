import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightEulerCutoff
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedGaussianDirichletHyperbola
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedGaussianZeroTail

/-! Principal prime-power and Dirichlet rows on the same finite arithmetic hyperbola. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightEulerHyperbola

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (projections projections_pack)
open LeanProofs.IPRA.Signum (sg_zero sg_succ)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_represents)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum sum_shift_first sum_canonical termsEqual)
open GaussianRationalFubini (row rowBody rowFirst row_entry rowSumBody row_sum_at)
open GaussianRationalHorner (qmul qzero canonical_unique ofGaussian_canonical zero_represents)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qzero_canonical qzero_add)
open GaussianReciprocalHorner (qmul_associative)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength)
open PrincipalRightEulerCutoff (cutoffConvolution cutoffDerivative data subst_data convolutionBody convolution_body_at
  rowBudget summed_at_cutoff_clock)
open PrincipalRightPrimePowerConvolution (convolution convolutionRow dirichletRow subst_dirichletRow)
open RetainedEulerCutoffClock (cutoffClock)
open RetainedEulerWeightedProduct (logWeight subst_logWeight)
open RetainedGaussianDirichletHyperbola (cell cellBody cell_body_at factorBody finite_hyperbola)
open RetainedGaussianZeroTail (zeroTail sum_without_zero_tail)
open RetainedPrimePowerConvolution (divisorBit divisor_log_zero)
open StandardGaussianFiniteFolds (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def field (i : Fin 7) (x : PTm n) : PTm n := at1 (projections 7 i) x

private theorem subst_field {r : ℕ} (i : Fin 7) (σ : Fin n → PTm r) (x : PTm n) :
    Syn.subst σ (field i x) = field i (Syn.subst σ x) := at1_subst _ _ _

def dirichletBody : PTm 2 :=
  let x := var 1
  dirichletRow (field 0 x) (field 2 x) (field 3 x) (field 4 x) (field 5 x) (field 6 x) (var 0)

theorem dirichlet_body_at (q l K p tpos tneg den m : PTm n) :
    Γ ⊢[PRAAx] inst2 dirichletBody m (data q l K p tpos tneg den) ≐
      dirichletRow q K p tpos tneg den m := by
  let xs : Fin 7 → PTm n := ![q,l,K,p,tpos,tneg,den]
  let x := data q l K p tpos tneg den
  have get (j : Fin 7) : Γ ⊢[PRAAx] field j x ≐ xs j := projections_pack xs j
  simp only [dirichletBody,inst2,subst_dirichletRow,subst_field,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have e : Γ ⊢[PRAAx] dirichletRow (field 0 x) (field 2 x) (field 3 x) (field 4 x) (field 5 x) (field 6 x) m ≐
      dirichletRow (xs 0) (xs 2) (xs 3) (xs 4) (xs 5) (xs 6) m := by
    ipra_congr (dirichletRow (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
      with [get 0,get 2,get 3,get 4,get 5,get 6,.eqRefl _]
  simpa [xs] using e

/-- The prime-power indicator and the original logarithm weight multiply the literal principal row. -/
def eulerBody : PTm 2 := qmul (logWeight (field 1 (var 1)) (var 0)) dirichletBody

theorem euler_body_at (q l K p tpos tneg den m : PTm n) :
    Γ ⊢[PRAAx] inst2 eulerBody m (data q l K p tpos tneg den) ≐
      qmul (logWeight l m) (dirichletRow q K p tpos tneg den m) := by
  let x := data q l K p tpos tneg den
  let xs : Fin 7 → PTm n := ![q,l,K,p,tpos,tneg,den]
  have hl : Γ ⊢[PRAAx] field 1 x ≐ l := projections_pack xs 1
  have read : Γ ⊢[PRAAx] logWeight (field 1 x) m ≐ logWeight l m := by
    ipra_congr (logWeight (var 0) (var 1) : PTm 2) with [hl,.eqRefl m] using [subst_logWeight]
  simp only [eulerBody,inst2,GaussianRationalHorner.subst_qmul,subst_logWeight,subst_field,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact qmul_congr read (dirichlet_body_at q l K p tpos tneg den m)

private abbrev matrixBody : PTm 3 := cellBody eulerBody dirichletBody

private theorem cell_as_convolution_row (q l K p tpos tneg den i j : PTm n) :
    Γ ⊢[PRAAx] inst3 matrixBody i j (data q l K p tpos tneg den) ≐
      convolutionRow q l K p tpos tneg den (succ i) (succ j) := by
  let m := succ i
  let d := succ j
  let x := data q l K p tpos tneg den
  let L := logWeight l d
  let A := dirichletRow q K p tpos tneg den d
  let B := dirichletRow q K p tpos tneg den (quo m d)
  let M := naturalPoint (divisorBit m d)
  have posBit : Γ ⊢[PRAAx] divisorBit m d ≐ eqb (rem m d) zero :=
    (congrMul (sg_succ j) (.eqRefl _)).eqTrans (one_mul _)
  have mask : Γ ⊢[PRAAx] radiusPoint (eqb (rem m d) zero) one ≐ M :=
    radius_congr posBit.eqSymm (.eqRefl one)
  have value : Γ ⊢[PRAAx] cell eulerBody dirichletBody m d x ≐ qmul M (qmul (qmul L A) B) :=
    qmul_congr mask (qmul_congr (euler_body_at q l K p tpos tneg den d)
      (dirichlet_body_at q l K p tpos tneg den (quo m d)))
  have grouped : Γ ⊢[PRAAx] qmul M (qmul (qmul L A) B) ≐ convolutionRow q l K p tpos tneg den m d :=
    (qmul_congr (.eqRefl M) (qmul_associative L A B)).eqTrans
      (qmul_associative M L (qmul A B)).eqSymm
  rw [cell_body_at]
  exact value.eqTrans grouped

private theorem conv_zero_bit (q l K p tpos tneg den m d : PTm n)
    (h : Γ ⊢[PRAAx] divisorBit m d ≐ zero) :
    Γ ⊢[PRAAx] convolutionRow q l K p tpos tneg den m d ≐ qzero :=
  (qmul_congr (divisor_log_zero l m d h) (.eqRefl _)).eqTrans (qmul_zero_left _)

private theorem zero_past_dividend (q l K p tpos tneg den i j : PTm n)
    (h : Γ ⊢[PRAAx] le (succ i) j) :
    Γ ⊢[PRAAx] inst3 matrixBody i j (data q l K p tpos tneg den) ≐ qzero := by
  let m := succ i
  let d := succ j
  have miss : Γ ⊢[PRAAx] neg (dvd d m) :=
    .impI (le_lt_absurd _ (dvd_le' (Common.succ_pos _) Prf.hyp0 (Common.succ_pos _)) (Order.lt_succ_of_le h.wk))
  have bit : Γ ⊢[PRAAx] divisorBit m d ≐ zero := mul_eq_zero_of_right (eqb_of_ne miss)
  exact (cell_as_convolution_row q l K p tpos tneg den i j).eqTrans
    (conv_zero_bit q l K p tpos tneg den m d bit)

private theorem convolution_positive_divisors (q l K p tpos tneg den i : PTm n) :
    Γ ⊢[PRAAx] convolution q l K p tpos tneg den (succ i) ≐
      row matrixBody i (succ i) (data q l K p tpos tneg den) := by
  let m := succ i
  let x := data q l K p tpos tneg den
  let y := PrincipalRightPrimePowerConvolution.data q l K p tpos tneg den m
  let body := PrincipalRightPrimePowerConvolution.body
  have firstEq := (PrincipalRightPrimePowerConvolution.body_at (Γ := Γ) q l K p tpos tneg den m zero).eqTrans
    (conv_zero_bit q l K p tpos tneg den m zero (mul_eq_zero_of_left sg_zero))
  have terms : Γ ⊢[PRAAx] termsEqual (LeanProofs.IPRA.shiftBody body) (rowBody matrixBody) m y (pairT i x) := by
    refine .allI (.impI ?_)
    simp only [m,x,y,Syn.shift,PrincipalRightPrimePowerConvolution.subst_data,subst_data,subst_pairT,PTm.subst_succ]
    rw [LeanProofs.IPRA.inst2_shiftBody]
    let s (u : PTm n) := Syn.shift u
    let j : PTm (n+1) := var 0
    let Δ := lt j (succ (s i)) :: Γ.map Fm.shift
    have first := PrincipalRightPrimePowerConvolution.body_at (Γ := Δ)
      (s q) (s l) (s K) (s p) (s tpos) (s tneg) (s den) (succ (s i)) (succ j)
    have second := (row_entry (Γ := Δ) matrixBody (s i) j
      (data (s q) (s l) (s K) (s p) (s tpos) (s tneg) (s den))).eqTrans
      (cell_as_convolution_row (s q) (s l) (s K) (s p) (s tpos) (s tneg) (s den) (s i) j)
    exact first.eqTrans second.eqSymm
  have rest := GaussianRationalFiniteSum.sum_congr_bounded (LeanProofs.IPRA.shiftBody body) (rowBody matrixBody) m y (pairT i x) terms
  exact (sum_shift_first body m y).eqTrans ((qadd_congr firstEq rest).eqTrans (qzero_add _ (sum_canonical _ _ _)))

private theorem matrix_row_as_convolution (q l K p tpos tneg den i X : PTm n)
    (hi : Γ ⊢[PRAAx] lt i X) :
    Γ ⊢[PRAAx] row matrixBody i X (data q l K p tpos tneg den) ≐
      convolution q l K p tpos tneg den (succ i) := by
  let x := data q l K p tpos tneg den
  have padding : Γ ⊢[PRAAx] zeroTail (rowBody matrixBody) (succ i) X (pairT i x) := by
    refine .allI (.impI (.impI ?_))
    simp only [x,Syn.shift,subst_data,subst_pairT,PTm.subst_succ]
    let s (u : PTm n) := Syn.shift u
    let j : PTm (n+1) := var 0
    let Δ := le (succ (s i)) j :: lt j (s X) :: Γ.map Fm.shift
    have first := row_entry (Γ := Δ) matrixBody (s i) j
      (data (s q) (s l) (s K) (s p) (s tpos) (s tneg) (s den))
    exact first.eqTrans (zero_past_dividend (s q) (s l) (s K) (s p) (s tpos) (s tneg) (s den) (s i) j Prf.hyp0)
  exact (sum_without_zero_tail (rowBody matrixBody) (succ i) X (pairT i x) hi padding).eqTrans
    (convolution_positive_divisors q l K p tpos tneg den i).eqSymm

def cutoffProduct (q l K p tpos tneg den X : PTm n) : PTm n :=
  sum (factorBody eulerBody dirichletBody) X (pairT X (data q l K p tpos tneg den))

theorem convolution_as_hyperbolic_product (q l K p tpos tneg den X : PTm n) :
    Γ ⊢[PRAAx] cutoffConvolution q l K p tpos tneg den X ≐ cutoffProduct q l K p tpos tneg den X := by
  let x := data q l K p tpos tneg den
  have divRows : Γ ⊢[PRAAx] rowFirst matrixBody X X x ≐ cutoffConvolution q l K p tpos tneg den X := by
    refine GaussianRationalFiniteSum.sum_congr_bounded (rowSumBody matrixBody) convolutionBody X (pairT X x) x (.allI (.impI ?_))
    simp only [x,Syn.shift,subst_data,subst_pairT]
    let s (u : PTm n) := Syn.shift u
    let j : PTm (n+1) := var 0
    let Δ := lt j (s X) :: Γ.map Fm.shift
    have first := row_sum_at (Γ := Δ) matrixBody j (s X)
      (data (s q) (s l) (s K) (s p) (s tpos) (s tneg) (s den))
    exact first.eqTrans ((matrix_row_as_convolution (s q) (s l) (s K) (s p)
      (s tpos) (s tneg) (s den) j (s X) Prf.hyp0).eqTrans
      (convolution_body_at (s q) (s l) (s K) (s p) (s tpos) (s tneg) (s den) j).eqSymm)
  exact divRows.eqSymm.eqTrans (finite_hyperbola eulerBody dirichletBody X x)

/-- The actual principal Euler product over positive pairs of product at most X approximates the log-weighted Dirichlet prefix. -/
theorem hyperbolic_product_at_cutoff_clock (q l floor p tpos tneg den X : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le (num 7) p) (hden : Γ ⊢[PRAAx] le one den) :
    let K := cutoffClock X floor p tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (cutoffProduct q l K p tpos tneg den X)
      (cutoffDerivative q l K p tpos tneg den X) (X*rowBudget X (binaryLength X) l p) (unit p*unit l) :=
  distance_congr (convolution_as_hyperbolic_product q l _ p tpos tneg den X) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (summed_at_cutoff_clock q l floor p tpos tneg den X hq hp hden)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightEulerHyperbola
