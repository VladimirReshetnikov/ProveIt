import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRawDifference
import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalHornerDerivative

/-! # The raw right-strip difference compared with the literal Horner derivative -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightRawDerivative

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedGridResolutionTerm (resolutionT)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianDominantPairAlgebra (radius_bounded radiusPoint)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate horner hornerF horner_zero horner_succ subst_horner positive_product qmul)
open GaussianRationalHornerDerivative (derivativePrefix prefixF prefix_zero prefix_succ subst_derivativePrefix)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (division_evaluation quotient quotient_length quotient_lookup subst_quotient
  qadd_congr qmul_congr qsub_congr qmul_zero_left qzero_canonical)
open GaussianRationalTravelScaling (inverse_radius)
open GaussianRationalVariableHornerBudget (denominator denominator_positive variation variation_prefix)
open GaussianReciprocalHorner (qadd_zero_right qsub_add_cancel)
open GaussianReconstructionRoots (distance_triangle)
open PrincipalRightRawDifference (adjacentQuotient adjacent_increment raw_adjacent_quotient_error)
open PrincipalRightStripSplitMargin (activeRightSample strip_evaluator_data)
open PrincipalTaylorSplit (source source_length)
open QuadraticRightBoxGrid (centeredVertex)
open QuadraticTaylorSplit (horizon)
open QuarticTaylorCoefficientProgram (anchor)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem derivative_prefix_as_quotient (C z N k : PTm n) (hk : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] derivativePrefix C z (succ k) ≐ horner (quotient C z N) z k := by
  let invariant := derivativePrefix (Syn.shift C) (Syn.shift z) (succ (var 0)) ≐
    horner (quotient (Syn.shift C) (Syn.shift z) (Syn.shift N)) (Syn.shift z) (var 0)
  have atIndex : Γ ⊢[PRAAx] invariant.subst (Syn.inst k) := by
    refine qfIndAtMost hk trivial ?_ ?_
    · have base := (prefix_succ (Γ := Γ) C z zero).eqTrans
        ((qadd_congr ((qmul_congr (prefix_zero C z) (.eqRefl z)).eqTrans (qmul_zero_left z))
          (horner_zero C z)).eqTrans (qadd_zero_right _ qzero_canonical))
      simpa [invariant] using base.eqTrans (horner_zero (quotient C z N) z).eqSymm
    · simp [invariant]
      refine .impI ?_
      let C' := Syn.shift C
      let z' := Syn.shift z
      let N' := Syn.shift N
      let j : PTm (n+1) := var 0
      exact (prefix_succ C' z' (succ j)).eqTrans
        ((qadd_congr (qmul_congr Prf.hyp1 (.eqRefl z')) (quotient_lookup C' z' N' j Prf.hyp0).eqSymm).eqTrans
          (horner_succ (quotient C' z' N') z' j).eqSymm)
  simpa [invariant] using atIndex

/-- The synthetic slope is the actual stored Horner derivative, including
the constant-polynomial case. -/
theorem derivative_eq_quotient_at_base (C z N : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ N) :
    Γ ⊢[PRAAx] GaussianRationalHornerDerivative.evaluate C z ≐ evaluate (quotient C z N) z :=
  (congrAp3 prefixF hC (.eqRefl C) (.eqRefl z)).eqTrans
    ((derivative_prefix_as_quotient C z N N (le_refl _)).eqTrans
      (congrAp3 hornerF (quotient_length C z N).eqSymm (.eqRefl _) (.eqRefl z)))

private theorem source_adjacent_as_quotient (C J S H i j N : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ N) (hS : Γ ⊢[PRAAx] le one S) :
    let z := centeredVertex J S H i j
    let w := centeredVertex J S H (succ i) j
    Γ ⊢[PRAAx] adjacentQuotient (evaluate C z) (evaluate C w) S ≐ evaluate (quotient C z N) w := by
  intro z w
  let Q := quotient C z N
  let u := evaluate Q w
  have delta := (qsub_congr (division_evaluation C z w N hC) (.eqRefl _)).eqTrans
    (qsub_add_cancel _ _ (GaussianRationalHorner.qmul_canonical _ _))
  have read := qmul_congr (.eqRefl (radiusPoint S one))
    (delta.eqTrans (qmul_congr (adjacent_increment J S H i j hS) (.eqRefl u)))
  exact read.eqTrans (qmul_roundtrip _ _ u (inverse_radius one S (le_refl one) hS)
    (GaussianRationalHorner.horner_canonical _ _ _))

/-- The finite derivative comparison keeps the two raw observations,
the original real increment, and the exact scheduled polynomial.
Its extra error is the actual synthetic quotient's variation over
that same increment. -/
theorem raw_adjacent_derivative_error (q J L S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le (num 8) L)
    (hS : Γ ⊢[PRAAx] le one S) (hleft : Γ ⊢[PRAAx] le (two*S) i)
    (hright : Γ ⊢[PRAAx] le (succ i) (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let t := reportSplitStage q J L
    let C := source q J (succ t)
    let z := centeredVertex J S H i j
    let Q := quotient C z (horizon q J (succ t))
    let B := num 16*resolutionT q L (J+num 8)
    let E := denominator Q*S
    let M := variation Q (anchor J) (length Q)
    let r := activeRightSample q J L S H i j
    let s := activeRightSample q J L S H (succ i) j
    Γ ⊢[PRAAx] distanceBounded (adjacentQuotient r s S) (GaussianRationalHornerDerivative.evaluate C z)
      (S*(num 7+num 7)*E+M*B) (B*E) := by
  intro t C z Q B E M r s
  let w := centeredVertex J S H (succ i) j
  let N := horizon q J (succ t)
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ (Common.one_le_succ (num 15)) (unit_positive _)
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ (denominator_positive Q) hS
  have len := source_length (Γ := Γ) q J (succ t)
  have first := (strip_evaluator_data q J L S H i j hq hL hS hleft
    (le_trans (le_succ_self i) hright) hj hH).andE₂.andE₁
  have second := (strip_evaluator_data q J L S H (succ i) j hq hL hS
    (le_trans hleft (le_succ_self i)) hright hj hH).andE₂.andE₁
  have step : Γ ⊢[PRAAx] distanceBounded w z one S :=
    bound_congr (adjacent_increment J S H i j hS).eqSymm (.eqRefl _) (.eqRefl _) (radius_bounded one S hS)
  have model := source_adjacent_as_quotient C J S H i j N len hS
  have velocity := derivative_eq_quotient_at_base C z N len
  have hvar := variation_prefix Q (anchor J) w z one S (length Q) second first hS step (le_refl _)
  have toDerivative := distance_congr model.eqSymm velocity.eqSymm (Common.mul_one_right M) (.eqRefl E) hvar
  exact distance_triangle _ _ _ _ B _ E hB hE
    (raw_adjacent_quotient_error q J L S H i j hq hL hS hleft hright hj hH) toDerivative

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightRawDerivative
