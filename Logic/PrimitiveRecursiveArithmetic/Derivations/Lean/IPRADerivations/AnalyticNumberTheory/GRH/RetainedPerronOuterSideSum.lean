import IPRADerivations.AnalyticNumberTheory.GRH.RetainedPerronOuterSideCells
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedPerronClosureEdgeWindow

/-! Sum the actual other three Perron sides, with a radius independent
of the shared refinement parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronOuterSideSum

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero subst_qzero positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_scale)
open GaussianRationalSyntheticDivision (qzero_add qzero_canonical qmul_zero_right)
open GaussianRationalNaturalScale (natScale_as_product)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalRiemannRefinement (termsDistance constantBody constant_entry constant_sum)
open GaussianNamedDifference (difference_distance)
open RetainedRectangleSubdivision (segment segmentBody segmentData segment_at subst_segmentData)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedPerronRationalWinding (chartDilation chartDenominator chartLeft)
open RetainedPerronWindingGeometry (closingScale)
open RetainedPerronClosureFold (rowF closureData subst_closureData)
open RetainedPerronOuterSideGeometry (farVertex farAbscissa far_abscissa_positive)
open RetainedPerronOuterSideCells
  (sideNumerator horizontal_cell_bound_with_denominator vertical_cell_bound_with_denominator)
open RetainedPerronClosureEdgeWindow (closureOtherSides)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def rowCap (f : PR 3) (a b d m B D : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶ distanceBounded (ap3 f (Syn.shift a+var 0) (Syn.shift b) (Syn.shift d))
    qzero (Syn.shift B) (Syn.shift D))

private theorem segment_bound (f : PR 3) (a b d m B D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (h : Γ ⊢[PRAAx] rowCap f a b d m B D) :
    Γ ⊢[PRAAx] distanceBounded (segment f a b d m) qzero (m*B) D := by
  have zeroSum := (constant_sum (Γ := Γ) qzero m).eqTrans
    ((natScale_as_product m qzero).eqTrans (qmul_zero_right _))
  refine distance_congr (.eqRefl _) zeroSum (.eqRefl _) (.eqRefl _)
    (GaussianRationalRiemannRefinement.sum_distance (segmentBody f) constantBody m (segmentData a b d) qzero
      B D hD (.allI (.impI ?_)))
  let s (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let Δ := lt i (s m) :: Γ.map Fm.shift
  have cells : Δ ⊢[PRAAx] distanceBounded (ap3 f (s a+i) (s b) (s d)) qzero (s B) (s D) :=
    .impE h.allOpen.wk Prf.hyp0
  simpa only [s,i,Δ,Syn.shift,subst_segmentData,subst_qzero,constant_entry] using
    distance_congr (segment_at (Γ := Δ) f (s a) (s b) (s d) i).eqSymm
      (.eqRefl _) (.eqRefl _) (.eqRefl _) cells

private theorem shift_le (p : Fm PTm (n+1)) (a b : PTm n) (h : Γ ⊢[PRAAx] le a b) :
    (p :: Γ.map Fm.shift) ⊢[PRAAx] le (Syn.shift a) (Syn.shift b) := by
  simpa only [Fm.shift,Syn.shift,subst_le] using h.shift.wk

/-- A cap for the actual common numerator at each horizontal boundary
cell, including its original selected rational height. -/
def horizontalNumeratorCapWithDenominator (C M S₀ U A B N : PTm n) (left top : Bool) : Fm PTm n :=
  let L := A*chartLeft M S₀
  let S := A*chartDenominator M S₀ left
  let V := A*U
  let W := rowCount S L
  let j := if top then zero+two*V else zero
  .all (lt (var 0) (Syn.shift W) ⟶
    bounded (sideNumerator (Syn.shift C) (Syn.shift M) (Syn.shift S₀) (Syn.shift U) (Syn.shift A)
      (Syn.shift L+var 0) (Syn.shift j) left) (Syn.shift B) (Syn.shift N))

/-- A cap for the exact common numerator at each far-vertical cell. -/
def verticalNumeratorCapWithDenominator (C M S₀ U A B N : PTm n) (left : Bool) : Fm PTm n :=
  let V := A*U
  let X := farVertex M S₀ A left
  .all (lt (var 0) (Syn.shift (two*V)) ⟶
    bounded (sideNumerator (Syn.shift C) (Syn.shift M) (Syn.shift S₀) (Syn.shift U) (Syn.shift A)
      (Syn.shift X) (var 0) left) (Syn.shift B) (Syn.shift N))

def horizontalNumeratorCap (C M S₀ U A B : PTm n) (left top : Bool) : Fm PTm n :=
  horizontalNumeratorCapWithDenominator C M S₀ U A B one left top

def verticalNumeratorCap (C M S₀ U A B : PTm n) (left : Bool) : Fm PTm n :=
  verticalNumeratorCapWithDenominator C M S₀ U A B one left

theorem subst_far_vertex {m : ℕ} (σ : Fin n → PTm m) (M S₀ A : PTm n) (left : Bool) :
    Syn.subst σ (farVertex M S₀ A left) =
      farVertex (Syn.subst σ M) (Syn.subst σ S₀) (Syn.subst σ A) left := by
  cases left <;>
    simp only [farVertex,chartDenominator,chartDilation,chartLeft,closingScale,Bool.false_eq_true,if_true,if_false,
      RetainedHorizontalContourGeometry.subst_rowCount,PTm.subst_add,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero]

private theorem horizontal_segment_bound (C J M S₀ U A B N : PTm n) (left top : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀)
    (hU : Γ ⊢[PRAAx] le one U) (hA : Γ ⊢[PRAAx] le one A)
    (hN : Γ ⊢[PRAAx] le one N)
    (numBound : Γ ⊢[PRAAx] horizontalNumeratorCapWithDenominator C M S₀ U A B N left top) :
    let Q := A*chartDenominator M S₀ left
    let L := A*chartLeft M S₀
    let V := A*U
    let j := if top then zero+two*V else zero
    Γ ⊢[PRAAx] distanceBounded (segment (rowF left true) L j (closureData C M Q V) (rowCount Q L))
      qzero ((M+two)*B*(S₀*S₀)) ((U*U)*N) := by
  let P := A*S₀
  let Q := A*chartDenominator M S₀ left
  let L := A*chartLeft M S₀
  let V := A*U
  let j := if top then zero+two*V else zero
  let W := rowCount Q L
  let f := rowF left true
  let d := closureData C M Q V
  have hv := positive_product _ _ hA hU
  have hVVN := positive_product _ _ (positive_product _ _ hv hv) hN
  have cell : Γ ⊢[PRAAx] rowCap f L j d W (B*P) ((V*V)*N) := by
    refine .allI (.impI ?_)
    let s (w : PTm n) := Syn.shift w
    let i : PTm (n+1) := var 0
    let p := lt i (s W)
    let Δ := p :: Γ.map Fm.shift
    have sj : s j = (if top then zero+two*(s A*s U) else zero) := by
      cases top <;> simp only [s,j,V,Syn.shift,Bool.false_eq_true,if_false,if_true,PTm.subst_mul,
        PTm.subst_add,PTm.subst_succ,PTm.subst_zero]
    have sQ : s Q = s A*chartDenominator (s M) (s S₀) left := by
      cases left <;> simp only [s,Q,Syn.shift,chartDenominator,chartDilation,closingScale,Bool.false_eq_true,
        if_true,if_false,PTm.subst_mul,PTm.subst_add,PTm.subst_succ,PTm.subst_zero]
    have sV : s V = s A*s U := by simp only [s,V,Syn.shift,PTm.subst_mul]
    have num : Δ ⊢[PRAAx] bounded (sideNumerator (s C) (s M) (s S₀) (s U) (s A) (s L+i) (s j) left) (s B) (s N) :=
      .impE numBound.allOpen.wk Prf.hyp0
    have h := horizontal_cell_bound_with_denominator (Γ := Δ) (s C) (s J) (s M) (s S₀) (s U) (s A) (s L+i) (s B) (s N) left top
      (by simpa only [s,Syn.shift,PTm.subst_succ,PTm.subst_zero] using shift_le p _ _ hM)
      (by simpa only [s,Syn.shift,PTm.subst_succ,PTm.subst_zero] using shift_le p _ _ hS₀)
      (by simpa only [s,Syn.shift,PTm.subst_succ,PTm.subst_zero] using shift_le p _ _ hU)
      (by simpa only [s,Syn.shift,PTm.subst_succ,PTm.subst_zero] using shift_le p _ _ hA)
      (Order.shift_one_le hN).wk (by simpa only [sj] using num)
    have sd : s d = closureData (s C) (s M) (s Q) (s V) := subst_closureData _ _ _ _ _
    have sBP : s (B*P) = s B*(s A*s S₀) := by simp only [s,P,Syn.shift,PTm.subst_mul]
    have sVV : s ((V*V)*N) = ((s A*s U)*(s A*s U))*s N := by simp only [s,V,Syn.shift,PTm.subst_mul]
    change Δ ⊢[PRAAx] distanceBounded (ap3 f (s L+i) (s j) (s d)) qzero (s (B*P)) (s ((V*V)*N))
    simpa only [f,sd,sj,sQ,sV,sBP,sVV] using h
  have ql : Γ ⊢[PRAAx] le Q L := by
    cases left
    · exact mul_le_mul_left A (mul_le_mul_left S₀ (le_add_right M two))
    · exact le_refl _
  have wL : Γ ⊢[PRAAx] le W L :=
    Order.monus_le_of_le_add (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left two ql))
  have paid : Γ ⊢[PRAAx] le ((W*(B*P))*((U*U)*N)) ((((M+two)*B)*(S₀*S₀))*((V*V)*N)) :=
    le_congr (.eqRefl _) (by dsimp only [L,chartLeft,closingScale,P,V]; ipra_ring)
      (mul_le_mul_right ((U*U)*N) (mul_le_mul_right (B*P) wL))
  exact distance_radius_mono _ _ _ _ _ _ hVVN (positive_product _ _ (positive_product _ _ hU hU) hN) paid
    (segment_bound f L j d W (B*P) ((V*V)*N) hVVN cell)

private theorem vertical_segment_bound (C J M S₀ U A B N : PTm n) (left : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀) (hA : Γ ⊢[PRAAx] le one A)
    (hN : Γ ⊢[PRAAx] le one N)
    (numBound : Γ ⊢[PRAAx] verticalNumeratorCapWithDenominator C M S₀ U A B N left) :
    let Q := A*chartDenominator M S₀ left
    let V := A*U
    let E := M*farAbscissa M left false
    Γ ⊢[PRAAx] distanceBounded (segment (rowF left false) zero (farVertex M S₀ A left)
      (closureData C M Q V) (two*V)) qzero ((two*U)*B) ((S₀*E)*N) := by
  let P := A*S₀
  let Q := A*chartDenominator M S₀ left
  let V := A*U
  let E := M*farAbscissa M left false
  let x := farVertex M S₀ A left
  let f := rowF left false
  let d := closureData C M Q V
  have hE := positive_product _ _ (le_trans Common.one_le_two hM) (far_abscissa_positive M left false hM)
  have hPEN := positive_product _ _ (positive_product _ _ (positive_product _ _ hA hS₀) hE) hN
  have cell : Γ ⊢[PRAAx] rowCap f zero x d (two*V) B ((P*E)*N) := by
    refine .allI (.impI ?_)
    let s (w : PTm n) := Syn.shift w
    let i : PTm (n+1) := var 0
    let p := lt i (s (two*V))
    let Δ := p :: Γ.map Fm.shift
    have sx : s x = farVertex (s M) (s S₀) (s A) left := subst_far_vertex _ _ _ _ _
    have sQ : s Q = s A*chartDenominator (s M) (s S₀) left := by
      cases left <;> simp only [s,Q,Syn.shift,chartDenominator,chartDilation,closingScale,Bool.false_eq_true,
        if_true,if_false,PTm.subst_mul,PTm.subst_add,PTm.subst_succ,PTm.subst_zero]
    have sV : s V = s A*s U := by simp only [s,V,Syn.shift,PTm.subst_mul]
    have sE : s E = s M*farAbscissa (s M) left false := by
      cases left <;> simp only [s,E,Syn.shift,farAbscissa,Bool.false_eq_true,if_true,if_false,
        PTm.subst_mul,PTm.subst_pred,PTm.subst_succ]
    have num : Δ ⊢[PRAAx] bounded (sideNumerator (s C) (s M) (s S₀) (s U) (s A) (s x) i left) (s B) (s N) :=
      .impE numBound.allOpen.wk Prf.hyp0
    have h := vertical_cell_bound_with_denominator (Γ := Δ) (s C) (s J) (s M) (s S₀) (s U) (s A) i (s B) (s N) left
      (by simpa only [s,Syn.shift,PTm.subst_succ,PTm.subst_zero] using shift_le p _ _ hM)
      (by simpa only [s,Syn.shift,PTm.subst_succ,PTm.subst_zero] using shift_le p _ _ hS₀)
      (by simpa only [s,Syn.shift,PTm.subst_succ,PTm.subst_zero] using shift_le p _ _ hA)
      (Order.shift_one_le hN).wk (by simpa only [sx] using num)
    have sd : s d = closureData (s C) (s M) (s Q) (s V) := subst_closureData _ _ _ _ _
    have sc : s ((P*E)*N) = ((s A*s S₀)*(s M*farAbscissa (s M) left false))*s N := by
      rw [show s ((P*E)*N) = s (P*E)*s N from PTm.subst_mul _ _ _,
        show s (P*E) = s P*s E from PTm.subst_mul _ _ _, sE]
      simp only [P,s,Syn.shift,PTm.subst_mul]
    have aligned : Δ ⊢[PRAAx] distanceBounded (ap3 f i (s x) (s d)) qzero (s B) (s ((P*E)*N)) := by
      simpa only [f,sx,sd,sQ,sV,sc] using h
    have e := congrAp3 (Γ := Δ) f (zero_add i).eqSymm (.eqRefl (s x)) (.eqRefl (s d))
    simpa only [s,i,Δ,p,Syn.shift,PTm.subst_zero] using
      distance_congr e (.eqRefl _) (.eqRefl _) (.eqRefl _) aligned
  exact distance_radius_mono _ _ _ _ _ _ hPEN (positive_product _ _ (positive_product _ _ hS₀ hE) hN)
    (le_of_eq_add (d := zero) (by dsimp only [P,V]; ipra_ring))
    (segment_bound f zero x d (two*V) B ((P*E)*N) hPEN cell)

/-- Uniform modulus estimate for the original three outer sides.
Its two terms are 2(M+2)B S₀²/(U²N) and 2UB/(S₀ M(M±1)N).
The computed common refinement disappears from both terms. -/
theorem closure_other_sides_bound_with_denominator (C J M S₀ U A B N : PTm n) (left : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀)
    (hU : Γ ⊢[PRAAx] le one U) (hA : Γ ⊢[PRAAx] le one A)
    (hN : Γ ⊢[PRAAx] le one N)
    (bot : Γ ⊢[PRAAx] horizontalNumeratorCapWithDenominator C M S₀ U A B N left false)
    (top : Γ ⊢[PRAAx] horizontalNumeratorCapWithDenominator C M S₀ U A B N left true)
    (far : Γ ⊢[PRAAx] verticalNumeratorCapWithDenominator C M S₀ U A B N left) :
    let D := U*U
    let E := S₀*(M*farAbscissa M left false)
    let H := (M+two)*B*(S₀*S₀)
    let V := (two*U)*B
    Γ ⊢[PRAAx] distanceBounded (closureOtherSides C M S₀ U A left) qzero (two*H*E+V*D) ((D*E)*N) := by
  let D := U*U
  let E := S₀*(M*farAbscissa M left false)
  let H := (M+two)*B*(S₀*S₀)
  let V := (two*U)*B
  have hd := positive_product _ _ hU hU
  have he := positive_product _ _ hS₀ (positive_product _ _ (le_trans Common.one_le_two hM)
    (far_abscissa_positive M left false hM))
  have b := horizontal_segment_bound C J M S₀ U A B N left false hM hS₀ hU hA hN bot
  have t := horizontal_segment_bound C J M S₀ U A B N left true hM hS₀ hU hA hN top
  have v := vertical_segment_bound C J M S₀ U A B N left hM hS₀ hA hN far
  have hdN := positive_product _ _ hd hN
  have heN := positive_product _ _ he hN
  have horizontal := distance_congr (.eqRefl _) (qsub_zero_right qzero qzero_canonical)
    (by change Γ ⊢[PRAAx] H+H ≐ two*H; ipra_ring) (.eqRefl _)
    (difference_distance _ _ _ _ _ _ _ hdN b t)
  have eH : Γ ⊢[PRAAx] (D*N)*E ≐ (D*E)*N := by ipra_ring
  have eV : Γ ⊢[PRAAx] (E*N)*D ≐ (D*E)*N := by ipra_ring
  have scaleH := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) eH (distance_radius_scale hdN he horizontal)
  have scaleV := distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) eV (distance_radius_scale heN hd v)
  have hDE := positive_product _ _ (positive_product _ _ hd he) hN
  cases left
  · exact distance_congr (.eqRefl _) (qzero_add qzero qzero_canonical) (.eqRefl _) (.eqRefl _)
      (GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hDE scaleH scaleV)
  · exact distance_congr (.eqRefl _) (qsub_zero_right qzero qzero_canonical) (.eqRefl _) (.eqRefl _)
      (difference_distance _ _ _ _ _ _ _ hDE scaleH scaleV)

theorem closure_other_sides_bound (C J M S₀ U A B : PTm n) (left : Bool)
    (hM : Γ ⊢[PRAAx] le two M) (hS₀ : Γ ⊢[PRAAx] le one S₀)
    (hU : Γ ⊢[PRAAx] le one U) (hA : Γ ⊢[PRAAx] le one A)
    (bot : Γ ⊢[PRAAx] horizontalNumeratorCap C M S₀ U A B left false)
    (top : Γ ⊢[PRAAx] horizontalNumeratorCap C M S₀ U A B left true)
    (far : Γ ⊢[PRAAx] verticalNumeratorCap C M S₀ U A B left) :
    let D := U*U
    let E := S₀*(M*farAbscissa M left false)
    let H := (M+two)*B*(S₀*S₀)
    let V := (two*U)*B
    Γ ⊢[PRAAx] distanceBounded (closureOtherSides C M S₀ U A left) qzero (two*H*E+V*D) (D*E) :=
  distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (Common.mul_one_right _)
    (closure_other_sides_bound_with_denominator C J M S₀ U A B one left hM hS₀ hU hA (le_refl one) bot top far)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronOuterSideSum
