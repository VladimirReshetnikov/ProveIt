import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedEulerCutoffClock
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedGaussianDirichletHyperbola
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedGaussianZeroTail

/-! The exact retained convolution is the hyperbolically truncated
product of the actual right-edge Euler and Dirichlet observations. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedEulerHyperbolicConvolution

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_le')
open LeanProofs.IPRA.Foundations.BoundedFormulas (at1 at1_subst)
open LeanProofs.IPRA.Foundations.BoundedSyntax (projections projections_pack)
open GaussianRationalHorner (qzero qmul canonical_unique ofGaussian_canonical zero_represents)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qzero_canonical qzero_add)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_represents)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum sum_shift_first sum_canonical)
open GaussianRationalFubini (row rowBody rowFirst row_entry rowSumBody row_sum_at)
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength binary_length_correct)
open ChangedLevelPrimeFactor (primeSample subst_primeSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RetainedPrimePowerConvolution (convolution convRow conv_row_original divisorBit)
open StandardGaussianFiniteFolds (naturalPoint)
open RetainedPrimePowerEulerLine (term)
open RetainedEulerSummedConvolution (cutoffConvolution cutoffDerivative cutoffClocks convolutionBody
  convolution_body_at data subst_data rowBudget summed_convolution)
open RetainedGaussianDirichletHyperbola (cell cellBody cell_body_at factorBody finite_hyperbola)
open RetainedGaussianZeroTail (zeroTail sum_without_zero_tail)
open RetainedEulerCutoffClock (cutoffClock cutoff_clock_valid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def field (i : Fin 9) (x : PTm n) : PTm n := at1 (projections 9 i) x

private theorem subst_field {r : ℕ} (i : Fin 9) (σ : Fin n → PTm r) (x : PTm n) :
    Syn.subst σ (field i x) = field i (Syn.subst σ x) := at1_subst _ _ _

/-- The unweighted Dirichlet observation on the same stored clocks
and ordinate as the literal prime-power Euler body. -/
def dirichletBody : PTm 2 :=
  let x := var 1
  primeSample (field 0 x) (field 1 x) (field 2 x) (field 4 x) (field 5 x) (var 0) two one
    (field 6 x) (field 7 x) (field 8 x)

theorem dirichlet_body_at (q ordinal c l K p tpos tneg den m : PTm n) :
    Γ ⊢[PRAAx] inst2 dirichletBody m (data q ordinal c l K p tpos tneg den) ≐
      primeSample q ordinal c K p m two one tpos tneg den := by
  let xs : Fin 9 → PTm n := ![q,ordinal,c,l,K,p,tpos,tneg,den]
  let x := data q ordinal c l K p tpos tneg den
  have get (j : Fin 9) : Γ ⊢[PRAAx] field j x ≐ xs j := projections_pack xs j
  simp only [dirichletBody,inst2,subst_primeSample,subst_field,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,two,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
  have eq : Γ ⊢[PRAAx] primeSample (field 0 x) (field 1 x) (field 2 x) (field 4 x)
      (field 5 x) m two one (field 6 x) (field 7 x) (field 8 x) ≐
      primeSample (xs 0) (xs 1) (xs 2) (xs 4) (xs 5) m two one (xs 6) (xs 7) (xs 8) := by
    ipra_congr (primeSample (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) two one (var 6) (var 7)
      (var 8) : PTm 9) with [get 0,get 1,get 2,get 4,get 5,.eqRefl _,get 6,get 7,get 8]
      using [subst_primeSample,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
  simpa [xs] using eq

/-- Read the original zero-indexed Euler table at a positive arithmetic index. -/
def eulerBody : PTm 2 :=
  inst2 RetainedPrimePowerEulerLine.body (pred (var 0)) (var 1)

theorem euler_body_at (q ordinal c l K p tpos tneg den j : PTm n) :
    Γ ⊢[PRAAx] inst2 eulerBody (succ j) (data q ordinal c l K p tpos tneg den) ≐
      term q ordinal c l K p tpos tneg den (succ j) := by
  simp only [eulerBody,inst2,subst_reindex2,LeanProofs.IPRA.PTm.subst_pred,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact (congrInst2 RetainedPrimePowerEulerLine.body (pred_succ j) (.eqRefl _)).eqTrans
    (RetainedPrimePowerEulerLine.body_at q ordinal c l K p tpos tneg den j)

private abbrev matrixBody : PTm 3 := cellBody eulerBody dirichletBody

private theorem cell_as_convolution_row (q ordinal c l K p tpos tneg den i j : PTm n) :
    Γ ⊢[PRAAx] inst3 matrixBody i j (data q ordinal c l K p tpos tneg den) ≐
      convRow q ordinal c l K p tpos tneg den (succ i) (succ j) := by
  let m := succ i
  let d := succ j
  let x := data q ordinal c l K p tpos tneg den
  have bit : Γ ⊢[PRAAx] divisorBit m d ≐ eqb (rem m d) zero :=
    (congrMul (sg_succ j) (.eqRefl _)).eqTrans (one_mul _)
  let E := term q ordinal c l K p tpos tneg den d
  let A := primeSample q ordinal c K p (quo m d) two one tpos tneg den
  have eul : Γ ⊢[PRAAx] inst2 eulerBody d x ≐ E :=
    euler_body_at q ordinal c l K p tpos tneg den j
  have dir : Γ ⊢[PRAAx] inst2 dirichletBody (quo m d) x ≐ A :=
    dirichlet_body_at q ordinal c l K p tpos tneg den (quo m d)
  have mask : Γ ⊢[PRAAx] radiusPoint (eqb (rem m d) zero) one ≐ naturalPoint (divisorBit m d) :=
    radius_congr bit.eqSymm (.eqRefl one)
  rw [cell_body_at]
  have value : Γ ⊢[PRAAx] cell eulerBody dirichletBody m d x ≐
      qmul (naturalPoint (divisorBit m d)) (qmul E A) := by
    unfold cell
    exact qmul_congr mask (qmul_congr eul dir)
  exact value.eqTrans (conv_row_original q ordinal c l K p tpos tneg den m d).eqSymm

private theorem conv_zero_bit (q ordinal c l K p tpos tneg den m d : PTm n)
    (h : Γ ⊢[PRAAx] divisorBit m d ≐ zero) :
    Γ ⊢[PRAAx] convRow q ordinal c l K p tpos tneg den m d ≐ qzero := by
  have z : Γ ⊢[PRAAx] radiusPoint (zero : PTm n) one ≐ qzero :=
    canonical_unique _ _ _ one (ofGaussian_canonical _ _ (le_refl _)) qzero_canonical (le_refl _)
      (radius_represents zero one (le_refl _)) (zero_represents one)
  exact (conv_row_original q ordinal c l K p tpos tneg den m d).eqTrans
    ((qmul_congr ((radius_congr h (.eqRefl one)).eqTrans z) (.eqRefl _)).eqTrans (qmul_zero_left _))

private theorem zero_past_dividend (q ordinal c l K p tpos tneg den i j : PTm n)
    (h : Γ ⊢[PRAAx] le (succ i) j) :
    Γ ⊢[PRAAx] inst3 matrixBody i j (data q ordinal c l K p tpos tneg den) ≐ qzero := by
  let m := succ i
  let d := succ j
  have miss : Γ ⊢[PRAAx] neg (dvd d m) :=
    .impI (le_lt_absurd _ (dvd_le' (Common.succ_pos _) Prf.hyp0 (Common.succ_pos _)) (Order.lt_succ_of_le h.wk))
  have bit : Γ ⊢[PRAAx] divisorBit m d ≐ zero := mul_eq_zero_of_right (eqb_of_ne miss)
  exact (cell_as_convolution_row q ordinal c l K p tpos tneg den i j).eqTrans
    (conv_zero_bit q ordinal c l K p tpos tneg den m d bit)

private theorem convolution_positive_divisors (q ordinal c l K p tpos tneg den i : PTm n) :
    Γ ⊢[PRAAx] convolution q ordinal c l K p tpos tneg den (succ i) ≐
      row matrixBody i (succ i) (data q ordinal c l K p tpos tneg den) := by
  let m := succ i
  let x := data q ordinal c l K p tpos tneg den
  let y := RetainedPrimePowerConvolution.data q ordinal c l K p tpos tneg den m
  let t := RetainedPrimePowerConvolution.body
  have firstEq := (RetainedPrimePowerConvolution.body_at (Γ := Γ)
    q ordinal c l K p tpos tneg den m zero).eqTrans
      (conv_zero_bit q ordinal c l K p tpos tneg den m zero (mul_eq_zero_of_left sg_zero))
  have terms : Γ ⊢[PRAAx] GaussianRationalFiniteSum.termsEqual (LeanProofs.IPRA.shiftBody t)
      (rowBody matrixBody) m y (pairT i x) := by
    refine .allI (.impI ?_)
    simp only [m,x,y,Syn.shift,RetainedPrimePowerConvolution.subst_data,subst_data,
      subst_pairT,ConciseIPRA.PTm.subst_succ]
    rw [LeanProofs.IPRA.inst2_shiftBody]
    let sh (u : PTm n) := Syn.shift u
    let j : PTm (n+1) := var 0
    let Δ := lt j (succ (sh i)) :: Γ.map Fm.shift
    have first := RetainedPrimePowerConvolution.body_at (Γ := Δ)
      (sh q) (sh ordinal) (sh c) (sh l) (sh K) (sh p) (sh tpos) (sh tneg) (sh den) (succ (sh i)) (succ j)
    have second := (row_entry (Γ := Δ) matrixBody (sh i) j
      (data (sh q) (sh ordinal) (sh c) (sh l) (sh K) (sh p) (sh tpos) (sh tneg) (sh den))).eqTrans
      (cell_as_convolution_row (sh q) (sh ordinal) (sh c) (sh l) (sh K) (sh p) (sh tpos) (sh tneg) (sh den) (sh i) j)
    exact first.eqTrans second.eqSymm
  have rest := GaussianRationalFiniteSum.sum_congr_bounded (LeanProofs.IPRA.shiftBody t)
    (rowBody matrixBody) m y (pairT i x) terms
  exact (sum_shift_first t m y).eqTrans ((qadd_congr firstEq rest).eqTrans
    (qzero_add _ (sum_canonical _ _ _)))

private theorem matrix_row_as_convolution (q ordinal c l K p tpos tneg den i X : PTm n)
    (hi : Γ ⊢[PRAAx] lt i X) :
    Γ ⊢[PRAAx] row matrixBody i X (data q ordinal c l K p tpos tneg den) ≐
      convolution q ordinal c l K p tpos tneg den (succ i) := by
  let x := data q ordinal c l K p tpos tneg den
  have padding : Γ ⊢[PRAAx] zeroTail (rowBody matrixBody) (succ i) X (pairT i x) := by
    refine .allI (.impI (.impI ?_))
    simp only [x,Syn.shift,subst_data,subst_pairT,ConciseIPRA.PTm.subst_succ]
    let sh (u : PTm n) := Syn.shift u
    let j : PTm (n+1) := var 0
    let Δ := le (succ (sh i)) j :: lt j (sh X) :: Γ.map Fm.shift
    have first := row_entry (Γ := Δ) matrixBody (sh i) j
      (data (sh q) (sh ordinal) (sh c) (sh l) (sh K) (sh p) (sh tpos) (sh tneg) (sh den))
    exact first.eqTrans
      (zero_past_dividend (sh q) (sh ordinal) (sh c) (sh l) (sh K) (sh p) (sh tpos) (sh tneg) (sh den)
        (sh i) j Prf.hyp0)
  exact (sum_without_zero_tail (rowBody matrixBody) (succ i) X (pairT i x) hi padding).eqTrans
    (convolution_positive_divisors q ordinal c l K p tpos tneg den i).eqSymm

/-- Product of the literal retained Euler and Dirichlet rows over
positive pairs with product at most the original cutoff. -/
def cutoffProduct (q ordinal c l K p tpos tneg den X : PTm n) : PTm n :=
  sum (factorBody eulerBody dirichletBody) X
    (pairT X (data q ordinal c l K p tpos tneg den))

/-- The two original finite arithmetic summations agree exactly before
any of the Euler or analytic observation errors are paid. -/
theorem convolution_as_hyperbolic_product (q ordinal c l K p tpos tneg den X : PTm n) :
    Γ ⊢[PRAAx] cutoffConvolution q ordinal c l K p tpos tneg den X ≐
      cutoffProduct q ordinal c l K p tpos tneg den X := by
  let x := data q ordinal c l K p tpos tneg den
  have divRows : Γ ⊢[PRAAx] rowFirst matrixBody X X x ≐ cutoffConvolution q ordinal c l K p tpos tneg den X := by
    refine GaussianRationalFiniteSum.sum_congr_bounded (rowSumBody matrixBody) convolutionBody X (pairT X x) x
      (.allI (.impI ?_))
    simp only [x,Syn.shift,subst_data,subst_pairT]
    let sh (u : PTm n) := Syn.shift u
    let j : PTm (n+1) := var 0
    let Δ := lt j (sh X) :: Γ.map Fm.shift
    have first := row_sum_at (Γ := Δ) matrixBody j (sh X)
      (data (sh q) (sh ordinal) (sh c) (sh l) (sh K) (sh p) (sh tpos) (sh tneg) (sh den))
    exact first.eqTrans ((matrix_row_as_convolution (sh q) (sh ordinal) (sh c) (sh l)
      (sh K) (sh p) (sh tpos) (sh tneg) (sh den) j (sh X) Prf.hyp0).eqTrans
      (convolution_body_at (sh q) (sh ordinal) (sh c) (sh l) (sh K) (sh p) (sh tpos) (sh tneg) (sh den) j).eqSymm)
  exact divRows.eqSymm.eqTrans (finite_hyperbola eulerBody dirichletBody X x)

/-- The original finite hyperbolically truncated Euler product
approximates the actual logarithm-weighted Dirichlet head. -/
theorem hyperbolic_product_at_derivative (q ordinal c l K p tpos tneg den X B : PTm n)
    (source : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q ordinal c p den)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c)
    (hK : Γ ⊢[PRAAx] cutoffClocks X K p tpos tneg den)
    (hB : Γ ⊢[PRAAx] le X (unit B)) :
    Γ ⊢[PRAAx] distanceBounded (cutoffProduct q ordinal c l K p tpos tneg den X)
      (cutoffDerivative q ordinal c l K p tpos tneg den X)
      (X*rowBudget X B l p) (unit p*unit l) :=
  distance_congr (convolution_as_hyperbolic_product q ordinal c l K p tpos tneg den X)
    (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (summed_convolution q ordinal c l K p tpos tneg den X B source hc hK hB)

/-- A common generated clock pays every factor comparison through X
while satisfying the original observation precision floor. -/
theorem hyperbolic_product_at_cutoff_clock (q ordinal c l floor p tpos tneg den X : PTm n)
    (source : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q ordinal c p den)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c) :
    let K := cutoffClock X floor p tpos tneg den
    Γ ⊢[PRAAx] distanceBounded (cutoffProduct q ordinal c l K p tpos tneg den X)
      (cutoffDerivative q ordinal c l K p tpos tneg den X)
      (X*rowBudget X (binaryLength X) l p) (unit p*unit l) :=
  hyperbolic_product_at_derivative q ordinal c l _ p tpos tneg den X (binaryLength X) source hc
    (cutoff_clock_valid X floor p tpos tneg den) (binary_length_correct X).andE₁

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedEulerHyperbolicConvolution
