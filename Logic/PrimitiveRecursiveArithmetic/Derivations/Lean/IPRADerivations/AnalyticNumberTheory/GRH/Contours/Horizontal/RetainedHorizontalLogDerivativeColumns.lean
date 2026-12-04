import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalLogDerivativeGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalLogDerivativeDiagonal

/-! The exact shifted moments and paid errors at each kernel degree. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalLogDerivativeColumns

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (qzero qadd qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (power bounded_product bound_congr)
open GaussianRationalConjugation (point point_bound)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalFubini (column columnBody column_entry)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianBalancedRadiusSyntax (unit unit_positive)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient)
open CountedDiskMixedOrbitMoments (mixedBody mixedSum mixed_at)
open CountedDiskPoissonGeometricError (samples sampleCount momentError)
open RetainedHorizontalLogDerivativeCoefficients (squareTable)
open RetainedHorizontalLogDerivativeFrequencies (twice_real_atoms ordinary_moment_error conjugated_moment_error)
open RetainedHorizontalLogDerivativeGrid (gridBody grid_at data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def projectedBody (t : PTm 2) (left : Bool) : PTm 2 :=
  inst2 t (var 0) (if left then fstT (var 1) else sndT (var 1))

private theorem projected_at (t : PTm 2) (left : Bool) (u v i : PTm n) :
    Γ ⊢[PRAAx] inst2 (projectedBody t left) i (pairT u v) ≐ inst2 t i (if left then u else v) := by
  cases left
  · have read : inst2 (projectedBody t false) i (pairT u v) = inst2 t i (sndT (pairT u v)) := by
      simp [projectedBody, inst2, Syn.subst_subst]
      congr 1
      funext k
      fin_cases k <;> simp
    rw [read]
    exact congrInst2 t (.eqRefl _) (snd_pair _ _)
  · have read : inst2 (projectedBody t true) i (pairT u v) = inst2 t i (fstT (pairT u v)) := by
      simp [projectedBody, inst2, Syn.subst_subst]
      congr 1
      funext k
      fin_cases k <;> simp
    rw [read]
    exact congrInst2 t (.eqRefl _) (fst_pair _ _)

private theorem projected_sum (t : PTm 2) (left : Bool) (N u v : PTm n) :
    Γ ⊢[PRAAx] sum (projectedBody t left) N (pairT u v) ≐ sum t N (if left then u else v) := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  cases left
  · simpa only [↓reduceIte, Bool.false_eq_true, subst_pairT, Syn.shift] using
      (projected_at (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) t false (Syn.shift u) (Syn.shift v) (var 0))
  · simpa only [↓reduceIte, subst_pairT, Syn.shift] using
      (projected_at (Γ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift) t true (Syn.shift u) (Syn.shift v) (var 0))

private def pairedBody (t : PTm 2) : PTm 2 :=
  GaussianRationalFiniteSum.addBody (projectedBody t true) (projectedBody t false)

private theorem paired_at (t : PTm 2) (u v i : PTm n) :
    Γ ⊢[PRAAx] inst2 (pairedBody t) i (pairT u v) ≐ qadd (inst2 t i u) (inst2 t i v) := by
  rw [pairedBody, GaussianRationalFiniteSum.inst2_addBody]
  exact qadd_congr (projected_at t true u v i) (projected_at t false u v i)

private theorem paired_sum (t : PTm 2) (N u v : PTm n) :
    Γ ⊢[PRAAx] sum (pairedBody t) N (pairT u v) ≐ qadd (sum t N u) (sum t N v) :=
  (GaussianRationalFiniteSum.sum_add (projectedBody t true) (projectedBody t false) N (pairT u v)).eqTrans
    (qadd_congr (projected_sum t true N u v) (projected_sum t false N u v))

def weightedCoefficient (d z e : PTm n) : PTm n :=
  qmul (exponentCoefficient (squareTable d) (d+d) e) (power z e)
ipra_subst weightedCoefficient

/-- Each column is exactly the sum of one ordinary and one conjugated
mixed orbit moment, multiplied by their original coefficient. -/
theorem column_moments (S d z c j N e : PTm n) :
    let W := weightedCoefficient d z e
    Γ ⊢[PRAAx] column gridBody e N (data S d z c j) ≐ qadd
      (qmul (qmul c W) (mixedSum S N j (succ e)))
      (qmul (qmul (point c) W) (mixedSum S N zero (j+succ e))) := by
  let W := weightedCoefficient d z e
  let L := qmul c W
  let R := qmul (point c) W
  let p := pairT S (pairT j (succ e))
  let q := pairT S (pairT zero (j+succ e))
  let t := multiplyBody mixedBody
  have read : Γ ⊢[PRAAx] column gridBody e N (data S d z c j) ≐
      sum (pairedBody t) N (pairT (pairT L p) (pairT R q)) := by
    refine GaussianRationalFiniteSum.sum_congr_bounded (columnBody gridBody) (pairedBody t) N _ _
      (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let X := Syn.shift S
    let D := Syn.shift d
    let Z := Syn.shift z
    let C := Syn.shift c
    let J := Syn.shift j
    let E := Syn.shift e
    let i : PTm (n+1) := var 0
    let U := weightedCoefficient D Z E
    let P := pairT X (pairT J (succ E))
    let Q := pairT X (pairT zero (J+succ E))
    let b := exponentCoefficient (squareTable D) (D+D) E
    have lhs := (column_entry (Γ := Δ) gridBody i E _).eqTrans
      ((grid_at X D Z C J i E).eqTrans (twice_real_atoms (entry X i) Z C b J E))
    have lhsTerm := (multiply_body_at (Γ := Δ) mixedBody (qmul C U) i P).eqTrans
      (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) (mixed_at X i J (succ E)))
    have rhsTerm := (multiply_body_at (Γ := Δ) mixedBody (qmul (point C) U) i Q).eqTrans
      (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) (mixed_at X i zero (J+succ E)))
    have rhs := (paired_at (Γ := Δ) t (pairT (qmul C U) P) (pairT (qmul (point C) U) Q) i).eqTrans
      (qadd_congr lhsTerm rhsTerm)
    simpa only [Δ, X, D, Z, C, J, E, i, W, L, R, p, q, U, P, Q, Syn.shift, subst_pairT,
      RetainedHorizontalLogDerivativeGrid.subst_data, subst_weightedCoefficient,
      GaussianRationalHorner.subst_qmul, GaussianRationalConjugation.subst_point, PTm.subst_add,
      ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using lhs.eqTrans rhs.eqSymm
  exact read.eqTrans ((paired_sum t N (pairT L p) (pairT R q)).eqTrans
    (qadd_congr (sum_multiply mixedBody L N p) (sum_multiply mixedBody R N q)))

/-- The paid error in both modes of one degree keeps the original
ordinary diagonal target. -/
theorem column_error (a T d z c j e B C : PTm n)
    (hb : Γ ⊢[PRAAx] bounded (weightedCoefficient d z e) B one)
    (hc : Γ ⊢[PRAAx] bounded c C one)
    (hE : Γ ⊢[PRAAx] lt (j+succ e) (sampleCount a))
    (hf : Γ ⊢[PRAAx] le (num 4*unit a*unit a) (unit T)) :
    let S := samples a T
    let N := sampleCount a
    Γ ⊢[PRAAx] distanceBounded (column gridBody e N (data S d z c j))
      (RetainedHorizontalLogDerivativeDiagonal.rowTerm d z c j N e)
      (two*((C*B)*momentError a)) (unit T) := by
  let W := weightedCoefficient d z e
  let L := qmul c W
  let R := qmul (point c) W
  let N := sampleCount a
  let A := momentError a
  let V := unit T
  have hV : Γ ⊢[PRAAx] le one V := unit_positive _
  have left : Γ ⊢[PRAAx] bounded L (C*B) one :=
    bound_congr (.eqRefl _) (.eqRefl _) (by ipra_ring)
      (bounded_product c W C one B one (le_refl one) (le_refl one) hc hb)
  have right : Γ ⊢[PRAAx] bounded R (C*B) one :=
    bound_congr (.eqRefl _) (.eqRefl _) (by ipra_ring)
      (bounded_product (point c) W C one B one (le_refl one) (le_refl one)
        (point_bound c C one (le_refl one) hc) hb)
  have hj : Γ ⊢[PRAAx] lt j N := lt_of_le_of_lt (le_add_right _ _) hE
  have he : Γ ⊢[PRAAx] lt (succ e) N := lt_of_le_of_lt (le_add_left _ _) hE
  have main := GaussianRationalRoundedPower.distance_mul_left_one hV left
    (ordinary_moment_error a T j e hj he hf)
  have small := (GaussianReconstructionRoots.distance_zero_iff _ _ _ hV).iffMpr
    (GaussianRationalReciprocal.bounded_product_one_left hV right (conjugated_moment_error a T j e hE hf))
  have total := GaussianNameArithmetic.sum_distance _ _ _ _ ((C*B)*A) ((C*B)*A) V hV main small
  exact GaussianRationalDistanceOrder.distance_congr (column_moments (samples a T) d z c j N e).eqSymm
    (GaussianReciprocalHorner.qadd_zero_right _ (GaussianRationalHorner.qmul_canonical _ _))
    (by ipra_ring) (.eqRefl _) total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalLogDerivativeColumns
