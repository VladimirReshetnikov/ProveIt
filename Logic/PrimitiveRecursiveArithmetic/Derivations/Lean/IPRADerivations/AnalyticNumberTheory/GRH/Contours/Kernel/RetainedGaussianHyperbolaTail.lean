import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedBoundedSquareSummation
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedGaussianDirichletHyperbola
import IPRADerivations.Analysis.Integration.Quadrature.GaussianRationalQuadratureDifference
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! Bounds on the terms omitted by the hyperbolic restriction inside
the ordinary product of two finite Gaussian heads. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedGaussianHyperbolaTail

open_ipra
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalDistanceOrder (distance_radius_mono_den)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalFiniteSum (sum subst_sum sum_index_congr multiplyBody multiply_body_at sum_multiply)
open GaussianRationalFiniteProduct (offset_at)
open GaussianRationalQuadratureDifference (differenceBody difference_body_at finite_sum_difference)
open RetainedGaussianDirichletHyperbola (factorBody factor_body_at)
open RetainedBoundedSquareSummation
  (squareRows square_row_at subst_squareRows prefix_bound prefix_gap window_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rectangularProduct (a b : PTm 2) (X x : PTm n) : PTm n :=
  qmul (sum (shiftBody a) X x) (sum (shiftBody b) X x)

def hyperbolicProduct (a b : PTm 2) (X x : PTm n) : PTm n :=
  sum (factorBody a b) X (pairT X x)

private def gapBody (a b : PTm 2) : PTm 2 :=
  differenceBody (multiplyBody (shiftBody a)) (factorBody a b)

private def gapData (b : PTm 2) (X x : PTm n) : PTm n :=
  pairT (pairT (sum (shiftBody b) X x) x) (pairT X x)

ipra_subst gapData [subst_sum,subst_pairT]

private theorem gap_as_difference (a b : PTm 2) (X x : PTm n) :
    Γ ⊢[PRAAx] sum (gapBody a b) X (gapData b X x) ≐
      qsub (rectangularProduct a b X x) (hyperbolicProduct a b X x) :=
  (finite_sum_difference (multiplyBody (shiftBody a)) (factorBody a b) X
    (pairT (sum (shiftBody b) X x) x) (pairT X x)).eqTrans
    (qsub_congr ((sum_multiply (shiftBody a) (sum (shiftBody b) X x) X x).eqTrans (qmul_commutative _ _))
      (.eqRefl _))

private theorem gap_row (a b : PTm 2) (X x i : PTm n) :
    let d := succ i
    let A := inst2 a d x
    Γ ⊢[PRAAx] inst2 (gapBody a b) i (gapData b X x) ≐
      qsub (qmul A (sum (shiftBody b) X x)) (qmul A (sum (shiftBody b) (quo X d) x)) := by
  let S := sum (shiftBody b) X x
  have left := multiply_body_at (Γ := Γ) (shiftBody a) S i x
  rw [inst2_shiftBody] at left
  exact (difference_body_at (multiplyBody (shiftBody a)) (factorBody a b) i (pairT S x) (pairT X x)).eqTrans
    (qsub_congr (left.eqTrans (qmul_commutative _ _)) (factor_body_at a b i X x))

private theorem row_bound (a b : PTm 2) (X x i Y A B D E : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E)
    (ha : Γ ⊢[PRAAx] squareRows (shiftBody a) zero X A D x)
    (hb : Γ ⊢[PRAAx] squareRows (shiftBody b) zero X B E x)
    (hi : Γ ⊢[PRAAx] lt i X) (hY : Γ ⊢[PRAAx] le one Y)
    (hYd : Γ ⊢[PRAAx] le (succ i*Y) X) :
    let d := succ i
    Γ ⊢[PRAAx] bounded (inst2 (gapBody a b) i (gapData b X x)) (A*B) (((D*E)*Y)*(d*d)) := by
  let d := succ i
  let Q := quo X d
  have hd := Common.succ_pos (Γ := Γ) i
  have hYQ : Γ ⊢[PRAAx] le Y Q := Division.le_quo_of_mul_le hd hYd
  have raw := square_row_at (shiftBody a) zero X A D x i ha hi
  rw [inst2_shiftBody] at raw
  have addr := congrSucc (zero_add (Γ := Γ) i)
  have left := bound_congr (.eqRefl _) (.eqRefl _) (congrMul (.eqRefl D) (congrMul addr addr)) raw
  have hDd := positive_product D (d*d) hD
    (positive_product d d (Common.one_le_of_pos hd) (Common.one_le_of_pos hd))
  have hEY := positive_product E Y hE hY
  have right := distance_radius_mono_den hEY (mul_le_mul_left E hYQ)
    (prefix_gap (shiftBody b) Q X B E x (le_trans hY hYQ) (Division.quo_le_self hd) hE hb)
  exact bound_congr (gap_row a b X x i).eqSymm (.eqRefl _) (by unfold d; ipra_ring)
    (distance_mul_left hDd hEY left right)

private theorem low_rows (a b : PTm 2) (X x Y A B D E : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E)
    (ha : Γ ⊢[PRAAx] squareRows (shiftBody a) zero X A D x)
    (hb : Γ ⊢[PRAAx] squareRows (shiftBody b) zero X B E x)
    (hY : Γ ⊢[PRAAx] le one Y) (hYX : Γ ⊢[PRAAx] le Y X)
    (hYY : Γ ⊢[PRAAx] le (Y*Y) X) :
    Γ ⊢[PRAAx] squareRows (gapBody a b) zero Y (A*B) ((D*E)*Y) (gapData b X x) := by
  refine .allI (.impI ?_)
  simp only [Syn.shift,subst_gapData,LeanProofs.IPRA.PTm.subst_mul,
    ConciseIPRA.PTm.subst_zero]
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := Γ.map Fm.shift
  let Κ := lt i (sh Y) :: Δ
  have ha' : Δ ⊢[PRAAx] squareRows (shiftBody a) zero (sh X) (sh A) (sh D) (sh x) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_squareRows,ConciseIPRA.PTm.subst_zero] using ha.shift
  have hb' : Δ ⊢[PRAAx] squareRows (shiftBody b) zero (sh X) (sh B) (sh E) (sh x) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_squareRows,ConciseIPRA.PTm.subst_zero] using hb.shift
  have hi : Κ ⊢[PRAAx] lt i (sh Y) := Prf.hyp0
  have hum : Δ ⊢[PRAAx] le (sh Y*sh Y) (sh X) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,LeanProofs.IPRA.PTm.subst_mul] using hYY.shift
  have gap := row_bound a b (sh X) (sh x) i (sh Y) (sh A) (sh B) (sh D) (sh E)
    (Order.shift_one_le hD).wk (Order.shift_one_le hE).wk ha'.wk hb'.wk
      (le_trans hi (Order.shift_le hYX).wk) (Order.shift_one_le hY).wk
      (le_trans (mul_le_mul_right (sh Y) hi) hum.wk)
  have e := congrSucc (zero_add (Γ := Κ) i).eqSymm
  exact bound_congr (.eqRefl _) (.eqRefl _) (congrMul (.eqRefl _) (congrMul e e)) gap

private theorem high_rows (a b : PTm 2) (X x Y A B D E : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E)
    (ha : Γ ⊢[PRAAx] squareRows (shiftBody a) zero X A D x)
    (hb : Γ ⊢[PRAAx] squareRows (shiftBody b) zero X B E x)
    (hYX : Γ ⊢[PRAAx] le Y X) :
    Γ ⊢[PRAAx] squareRows (offB (gapBody a b)) Y (monus X Y) (A*B) (D*E)
      (pairT Y (gapData b X x)) := by
  refine .allI (.impI ?_)
  simp only [Syn.shift,subst_gapData,subst_pairT,LeanProofs.IPRA.PTm.subst_mul,
    LeanProofs.IPRA.PTm.subst_monus]
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let j := sh Y+i
  let Δ := Γ.map Fm.shift
  let Κ := lt i (monus (sh X) (sh Y)) :: Δ
  have ha' : Δ ⊢[PRAAx] squareRows (shiftBody a) zero (sh X) (sh A) (sh D) (sh x) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_squareRows,ConciseIPRA.PTm.subst_zero] using ha.shift
  have hb' : Δ ⊢[PRAAx] squareRows (shiftBody b) zero (sh X) (sh B) (sh E) (sh x) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_squareRows,ConciseIPRA.PTm.subst_zero] using hb.shift
  have hi : Κ ⊢[PRAAx] lt i (monus (sh X) (sh Y)) := Prf.hyp0
  have live : Κ ⊢[PRAAx] lt j (sh X) :=
    le_congr (add_succ (sh Y) i) (eq_add_of_le (Order.shift_le hYX).wk).eqSymm (add_le_add_left _ hi)
  have gap := row_bound a b (sh X) (sh x) j one (sh A) (sh B) (sh D) (sh E)
    (Order.shift_one_le hD).wk (Order.shift_one_le hE).wk ha'.wk hb'.wk live (le_refl one)
      (le_congr (Common.mul_one_right (succ j)).eqSymm (.eqRefl _) live)
  exact bound_congr (offset_at (gapBody a b) (sh Y) i (gapData b (sh X) (sh x))).eqSymm
    (.eqRefl _) (congrMul (Common.mul_one_right _) (.eqRefl _)) gap

/-- The omitted pairs cost at most 3*A*B/(D*E*Y) at any positive
square cutoff Y² at most X. Both heads use exactly the same rows. -/
theorem rectangular_at_hyperbola (a b : PTm 2) (X x Y A B D E : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E)
    (ha : Γ ⊢[PRAAx] squareRows (shiftBody a) zero X A D x)
    (hb : Γ ⊢[PRAAx] squareRows (shiftBody b) zero X B E x)
    (hY : Γ ⊢[PRAAx] le one Y) (hYY : Γ ⊢[PRAAx] le (Y*Y) X) :
    Γ ⊢[PRAAx] distanceBounded (rectangularProduct a b X x) (hyperbolicProduct a b X x)
      (num 3*(A*B)) ((D*E)*Y) := by
  let z := gapData b X x
  let t := gapBody a b
  let R := monus X Y
  have hYX : Γ ⊢[PRAAx] le Y X :=
    le_trans (le_congr (one_mul Y) (.eqRefl _) (mul_le_mul_right Y hY)) hYY
  have hDE := positive_product _ _ hD hE
  have hDEY := positive_product _ _ hDE hY
  have low := prefix_bound t Y (A*B) ((D*E)*Y) z hY hDEY
    (low_rows a b X x Y A B D E hD hE ha hb hY hYX hYY)
  have high := window_bound (offB t) Y R (A*B) (D*E) (pairT Y z) hY hDE
    (high_rows a b X x Y A B D E hD hE ha hb hYX)
  have split := (sum_index_congr t (eq_add_of_le hYX) (.eqRefl z)).eqTrans
    (GaussianRationalMatrixFiniteSums.sum_split t Y R z)
  exact bound_congr ((gap_as_difference a b X x).eqSymm.eqTrans split).eqSymm (by ipra_ring) (.eqRefl _)
    (bounded_sum_same _ _ _ _ _ hDEY low high)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedGaussianHyperbolaTail
