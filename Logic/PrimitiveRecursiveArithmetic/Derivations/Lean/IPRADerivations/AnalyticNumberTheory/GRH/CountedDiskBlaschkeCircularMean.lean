import IPRADerivations.AnalyticNumberTheory.GRH.CountedDiskBlaschkeRemainderPolynomial
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalClosedNormBall
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianUniformFiniteSumBound

/-! # A finite circular mean receiver for the counted disk -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskBlaschkeCircularMean

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (canonical evaluate subst_evaluate qzero qmul ofGaussian)
open GaussianRationalMetric (bounded distanceBounded qnormSq bounded_of_same_denominator)
open GaussianRationalLowerBounds (lower)
open GaussianRationalClosedNormBall (closureDenominator bounded_of_close)
open GaussianRationalFiniteSum (sum)
open GaussianUniformFiniteSumBound (summandsBounded uniform_sum_bound)
open GaussianRationalReciprocal (bounded_product)
open GaussianEuclideanDistanceName (fraction)
open CountedDiskBlaschkeRemainderPolynomial (remainderBuffer remainder_factorization)
open CountedDiskBlaschkeFactorization (linearProduct)
open CountedDiskBlaschkeCount (rootRadii remainder_boundary_bound count_of_center)
open ComplexLogarithmRemainder (oneCode normSq_one normSq_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def evaluationBody : PTm 2 := evaluate (fstT (var 1)) (entry (sndT (var 1)) (var 0))

def circularMean (C S m : PTm n) :=
  qmul (ofGaussian oneCode m) (sum evaluationBody m (pairT C S))

private theorem evaluation_at (C S i : PTm n) :
    Γ ⊢[PRAAx] inst2 evaluationBody i (pairT C S) ≐ evaluate C (entry S i) := by
  simp only [evaluationBody, inst2, subst_evaluate, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (evaluate (var 0) (entry (var 1) (var 2)) : PTm 3)
    with [fst_pair _ _, snd_pair _ _, .eqRefl i] using [subst_evaluate, subst_entry]

/-- Each exact circle sample supplies the original polynomial cap and
the matching evaluation of its selected linear factors. -/
def circleRows (P C R N S m M : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    let w := entry (Syn.shift S) (var 0)
    canonical w ⋏ qnormSq w ≐ fraction one one ⋏
      bounded (evaluate (Syn.shift P) w) (Syn.shift M) one ⋏
      evaluate (Syn.shift P) w ≐ qmul (evaluate (Syn.shift C) w) (linearProduct (Syn.shift R) (Syn.shift N) w))

/-- The exact mean of the actual finitely many remainder values is in
the original integer-radius ball. -/
theorem remainder_mean_bound (P C R d N S m M : PTm n)
    (hc : Γ ⊢[PRAAx] LeanProofs.IPRA.Foundations.SequenceComposition.length C ≐ succ d)
    (hroot : Γ ⊢[PRAAx] rootRadii R N) (hm : Γ ⊢[PRAAx] le one m)
    (hrows : Γ ⊢[PRAAx] circleRows P C R N S m M) :
    Γ ⊢[PRAAx] bounded (circularMean (remainderBuffer C R d N) S m) M one := by
  let B := remainderBuffer C R d N
  have rows : Γ ⊢[PRAAx] summandsBounded evaluationBody m (pairT B S) M one := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
    let w := entry (Syn.shift S) (var 0)
    have current : Δ ⊢[PRAAx] canonical w ⋏ qnormSq w ≐ fraction one one ⋏
        bounded (evaluate (Syn.shift P) w) (Syn.shift M) one ⋏
        evaluate (Syn.shift P) w ≐ qmul (evaluate (Syn.shift C) w) (linearProduct (Syn.shift R) (Syn.shift N) w) :=
      hrows.allOpen.wk.impE Prf.hyp0
    have roots : Δ ⊢[PRAAx] rootRadii (Syn.shift R) (Syn.shift N) := by
      simpa only [Fm.shift, Syn.shift, CountedDiskBlaschkeCount.subst_rootRadii] using hroot.shift.wk
    have len : Δ ⊢[PRAAx] LeanProofs.IPRA.Foundations.SequenceComposition.length (Syn.shift C) ≐
        succ (Syn.shift d) := by
      simpa only [Syn.shift, LeanProofs.IPRA.Foundations.SequenceComposition.subst_length,
        ConciseIPRA.PTm.subst_succ] using (Order.shift_eq hc).wk
    have fact := remainder_factorization (Syn.shift C) (Syn.shift R) (Syn.shift d) (Syn.shift N)
      (evaluate (Syn.shift P) w) w len (GaussianRationalPowerAlgebra.unit_bounded w current.andE₂.andE₁)
      roots current.andE₂.andE₂.andE₂
    have chart : Syn.shift B = remainderBuffer (Syn.shift C) (Syn.shift R) (Syn.shift d) (Syn.shift N) := by
      simp only [B, Syn.shift, CountedDiskBlaschkeRemainderPolynomial.subst_remainderBuffer]
    have cap := remainder_boundary_bound (Syn.shift R) (Syn.shift N) w _ _
      (Syn.shift M) current.andE₁ current.andE₂.andE₁ roots (GaussianRationalHorner.horner_canonical _ _ _)
      fact current.andE₂.andE₂.andE₁
    have rowEq := (evaluation_at (Γ := Δ) (Syn.shift B) (Syn.shift S) (var 0)).eqTrans
      (show Δ ⊢[PRAAx] evaluate (Syn.shift B) w ≐
          evaluate (remainderBuffer (Syn.shift C) (Syn.shift R) (Syn.shift d) (Syn.shift N)) w
        by rw [chart]; exact .eqRefl _)
    have pairEq : Syn.shift (pairT B S) = pairT (Syn.shift B) (Syn.shift S) := by
      simp only [Syn.shift, subst_pairT]
    have oneEq : Syn.shift (one : PTm n) = one := by
      simp only [Syn.shift, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    change Δ ⊢[PRAAx] bounded (inst2 evaluationBody (var 0) (Syn.shift (pairT B S)))
      (Syn.shift M) (Syn.shift one)
    rw [pairEq, oneEq]
    exact GaussianRationalReciprocal.bound_congr rowEq.eqSymm (.eqRefl _) (.eqRefl _) cap
  have total := uniform_sum_bound evaluationBody m (pairT B S) M one (le_refl one) rows
  have recip : Γ ⊢[PRAAx] bounded (ofGaussian oneCode m) one m :=
    bounded_of_same_denominator hm (GaussianRationalHorner.ofGaussian_represents _ _ hm)
      (le_congr normSq_one.eqSymm (one_mul one).eqSymm (le_refl one))
  have scaled := bounded_product _ _ one m (m*M) one hm (le_refl one) recip total
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ M one
    (Common.one_le_mul _ _ hm (le_refl one)) (le_refl one)
    (le_of_eq_add (d := zero) (by ipra_ring)) scaled

/-- A sufficiently accurate circular mean for the actual remainder
certifies the exact counted-disk root bound. -/
theorem count_at_circular_mean (P C R d N S m M β : PTm n)
    (hc : Γ ⊢[PRAAx] LeanProofs.IPRA.Foundations.SequenceComposition.length C ≐ succ d)
    (hroot : Γ ⊢[PRAAx] rootRadii R N) (hm : Γ ⊢[PRAAx] le one m)
    (hrows : Γ ⊢[PRAAx] circleRows P C R N S m M)
    (hcenter : Γ ⊢[PRAAx] evaluate P qzero ≐ qmul (evaluate C qzero) (linearProduct R N qzero))
    (hf : Γ ⊢[PRAAx] lower (evaluate P qzero) one two)
    (hM : Γ ⊢[PRAAx] le (two*M) (pw two β))
    (hmean : let B := remainderBuffer C R d N
      let g := evaluate B qzero
      Γ ⊢[PRAAx] distanceBounded g (circularMean B S m) one (closureDenominator g M)) :
    Γ ⊢[PRAAx] le N (num 11*β) := by
  have hz : Γ ⊢[PRAAx] bounded (qzero : PTm n) one one :=
    bounded_of_same_denominator (le_refl one) (GaussianRationalHorner.zero_represents one)
      (le_congr normSq_zero.eqSymm (.eqRefl _) (zero_le _))
  exact count_of_center R N _ _ M β hroot
    (remainder_factorization C R d N _ _ hc hz hroot hcenter) hf
    (bounded_of_close _ _ M (remainder_mean_bound P C R d N S m M hc hroot hm hrows) hmean) hM

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskBlaschkeCircularMean
