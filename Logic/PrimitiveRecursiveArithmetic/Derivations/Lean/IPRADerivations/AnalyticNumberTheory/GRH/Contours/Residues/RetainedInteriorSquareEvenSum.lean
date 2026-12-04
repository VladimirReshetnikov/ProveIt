import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectangleSubdivision
import IPRADerivations.Analysis.Trigonometry.Arctangent.PartialSums.GaussianArctangentPartialQuadrature
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFiniteSumReversal
import IPRADerivations.Probability.MedianWeighted

/-! # Exact finite reflection of the doubled arctangent interval -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorSquareEvenSum

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open GaussianArctangentCayleyStep (increment)
open GaussianArctangentPartialQuadrature (rowBody row_at observation observation_source prefix_as_sum subst_increment)
open GaussianRationalHorner (qadd)
open GaussianRationalMetric (qsub)
open GaussianRationalFiniteSum (sum sum_index_congr)
open GaussianRationalFiniteSumReversal (reverseBody reverse_body_at sum_reverse)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)
open GaussianNameArithmetic (sum_difference_cancel_left sum_difference_cancel_right)
open RetainedRectangleSubdivision (segment segmentBody segmentData subst_segmentData segment_at segment_congr segment_split)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def absIncrementF : PR 3 := PTm.toPR (increment (var 1) (ad (var 0) (var 1)) : PTm 3)

def symmetricSum (K : PTm n) : PTm n := segment absIncrementF zero K zero (two*K)

theorem abs_increment_at (j K u : PTm n) :
    Γ ⊢[PRAAx] ap3 absIncrementF j K u ≐ increment K (ad j K) := by
  simpa only [absIncrementF,ap3,subst_increment,ad,PTm.subst_add,PTm.subst_monus,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one] using
    toPR_eq (Γ := Γ) (increment (var 1) (ad (var 0) (var 1)) : PTm 3) ![j,K,u]

private theorem increment_congr (K : PTm n) {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] increment K a ≐ increment K b := by
  ipra_congr (increment (var 0) (var 1) : PTm 2) with [.eqRefl K,h]

private theorem upper_abs (K j : PTm n) : Γ ⊢[PRAAx] ad (K+j) K ≐ j :=
  (congrAdd (add_monus' j K) (le_add_right K j)).eqTrans (add_zero j)

private theorem lower_abs (K j : PTm n) (hj : Γ ⊢[PRAAx] lt j K) :
    Γ ⊢[PRAAx] ad j K ≐ succ (monus K (succ j)) :=
  (congrAdd (le_of_lt hj) (.eqRefl _)).eqTrans
    ((zero_add _).eqTrans (Common.monus_succ_of_lt hj))

private theorem positive_half (K : PTm n) :
    Γ ⊢[PRAAx] segment absIncrementF K K zero K ≐ sum rowBody K K := by
  refine GaussianRationalFiniteSum.sum_congr_bounded (segmentBody absIncrementF) rowBody K
    (segmentData K K zero) K (.allI (.impI ?_))
  let s := Syn.shift K
  let j : PTm (n+1) := var 0
  let Δ := lt j s :: Γ.map Fm.shift
  have e := (segment_at (Γ := Δ) absIncrementF s s zero j).eqTrans
    ((abs_increment_at (s+j) s zero).eqTrans (increment_congr s (upper_abs s j)))
  simpa only [s,j,Δ,Syn.shift,subst_segmentData,ConciseIPRA.PTm.subst_zero,row_at] using e

private theorem negative_half (K : PTm n) :
    Γ ⊢[PRAAx] segment absIncrementF zero K zero K ≐ sum (shiftBody rowBody) K K := by
  refine (GaussianRationalFiniteSum.sum_congr_bounded (segmentBody absIncrementF) (reverseBody (shiftBody rowBody)) K
    (segmentData zero K zero) (GaussianRationalFiniteSumReversal.data K K) (.allI (.impI ?_))).eqTrans
    (sum_reverse _ _ _)
  let s := Syn.shift K
  let j : PTm (n+1) := var 0
  let Δ := lt j s :: Γ.map Fm.shift
  have e := (segment_at (Γ := Δ) absIncrementF zero s zero j).eqTrans
    ((congrAp3 absIncrementF (zero_add j) (.eqRefl s) (.eqRefl zero)).eqTrans
      ((abs_increment_at j s zero).eqTrans (increment_congr s (lower_abs s j Prf.hyp0))))
  have r := reverse_body_at (Γ := Δ) (shiftBody rowBody) j s s
  rw [inst2_shiftBody,row_at] at r
  simpa only [s,j,Δ,Syn.shift,subst_segmentData,GaussianRationalFiniteSumReversal.subst_data,
    ConciseIPRA.PTm.subst_zero] using e.eqTrans r.eqSymm

/-- Reindex the strictly negative half to the native rows 1 through K.
The nonnegative half uses the unchanged rows 0 through K−1. -/
theorem symmetric_sum_split (K : PTm n) :
    Γ ⊢[PRAAx] symmetricSum K ≐ qadd (sum (shiftBody rowBody) K K) (sum rowBody K K) := by
  refine (segment_congr absIncrementF (.eqRefl zero) (.eqRefl K) (.eqRefl zero) (by ipra_ring : Γ ⊢[PRAAx] two*K ≐ K+K)).eqTrans ?_
  exact (segment_split absIncrementF zero K zero K K).eqTrans
    (qadd_congr (negative_half K) ((segment_congr absIncrementF (zero_add K) (.eqRefl K) (.eqRefl _) (.eqRefl _)).eqTrans
      (positive_half K)))

/-- The shifted positive interval differs from the native left-endpoint
quadrature by exactly the last row minus the first row. -/
theorem shifted_correction (K : PTm n) :
    Γ ⊢[PRAAx] qsub (sum (shiftBody rowBody) K K) (sum rowBody K K) ≐
      qsub (increment K K) (increment K zero) := by
  let t := sum (shiftBody rowBody) K K
  let u := sum rowBody K K
  let a := increment K zero
  let b := increment K K
  have e := (GaussianRationalFiniteSum.sum_shift_first (Γ := Γ) rowBody K K).eqSymm.eqTrans
    (GaussianRationalFiniteSum.sum_succ (Γ := Γ) rowBody K K)
  rw [row_at,row_at] at e
  have f : Γ ⊢[PRAAx] qsub (qadd a t) (qadd a u) ≐ qsub (qadd u b) (qadd u a) :=
    qsub_congr e (GaussianReciprocalHorner.qadd_commutative _ _)
  exact (sum_difference_cancel_left a t u).eqSymm.eqTrans
    (f.eqTrans (sum_difference_cancel_left u b a))

/-- The only discrepancy from twice the native at-one quadrature is the
exact endpoint row difference. -/
theorem symmetric_correction (K : PTm n) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] qsub (symmetricSum K) (qadd (observation one one K) (observation one one K)) ≐
      qsub (increment K K) (increment K zero) := by
  let u := sum rowBody K K
  let t := sum (shiftBody rowBody) K K
  have obs : Γ ⊢[PRAAx] observation one one K ≐ u :=
    (prefix_as_sum (one*K) (one*K) _ (observation_source one K (le_refl _) hK) (le_refl _)).eqTrans
      (sum_index_congr _ (one_mul K) (one_mul K))
  exact (qsub_congr (symmetric_sum_split K) (qadd_congr obs obs)).eqTrans
    ((sum_difference_cancel_right t u u).eqTrans (shifted_correction K))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedInteriorSquareEvenSum
