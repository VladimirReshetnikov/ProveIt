import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedVerticalMeshCells
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhaseVariation
import IPRADerivations.Probability.RepresentedExpectation

/-! # Actual vertical phase observations on a refined ordinate cell -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVerticalPhaseMesh

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open ComplexLogarithmRemainder (code eval_re_code eval_im_code)
open GaussianRootAlgebra (equal_of_values re_neg im_neg)
open GaussianRationalHorner (positive_product canonical_unique represents_congr ofGaussian_represents ofGaussian_canonical)
open GaussianRationalMetric (bounded distanceBounded qnegative_canonical)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianGammaFiniteApproximantName (logF log_regular)
open ComplexPhase (coefficient coefficient_represents exponentF exponentData logClock sample subst_exponentData)
open ComplexPhaseVariation (exponent_query exponentDifferenceF exponentDifferenceData subst_exponentDifferenceData
  exponentDifference_bound sample_of_difference_envelope coefficient_bound)
open RetainedHorizontalContourGeometry (centered)
open RetainedVerticalMeshCells (centered_distance)
open QuarticTaylorCoefficientProgram (anchor)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem coefficient_centered (J S a b : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] coefficient b a S ≐ centered J (S*anchor J) S a b := by
  let z := code (⟨S*anchor J,S*anchor J⟩ : ZT n) (⟨a,b⟩ : ZT n)
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (ComplexLogarithmRemainder.neg (ComplexPhase.numerator b a)) z := by
    apply equal_of_values
    · rw [re_neg]
      dsimp only [z,ComplexPhase.numerator]
      rw [eval_re_code,eval_re_code]
      simp only [ZT.toZ,ZT.ofNat]
      ipra_simps
      ring
    · rw [im_neg]
      dsimp only [z,ComplexPhase.numerator]
      rw [eval_im_code,eval_im_code]
      simp only [ZT.toZ]
      ring
  exact canonical_unique _ _ z S (qnegative_canonical _) (ofGaussian_canonical _ _ hS) hS
    (represents_congr (.eqRefl _) e (.eqRefl _) (coefficient_represents b a S hS))
    (ofGaussian_represents _ _ hS)

theorem coefficient_distance (S U K j : PTm n) (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] distanceBounded (coefficient (K*U) j (K*S)) (coefficient U (quo j K) S) one S := by
  let J : PTm n := zero
  have fine := coefficient_centered J (K*S) j (K*U) (positive_product _ _ hK hS)
  have e : Γ ⊢[PRAAx] centered J ((K*S)*anchor J) (K*S) j (K*U) ≐
      centered J (K*(S*anchor J)) (K*S) j (K*U) := by
    ipra_congr (centered (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl J,mul_assoc _ _ _,.eqRefl (K*S),.eqRefl j,.eqRefl (K*U)]
  exact distance_congr (fine.eqTrans e).eqSymm (coefficient_centered J S (quo j K) U hS).eqSymm
    (.eqRefl _) (.eqRefl _) (centered_distance J (S*anchor J) S U K j hS hK)

private theorem log_clocks_distance (N p a b D x y E : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] distanceBounded (ap2 logF (logClock p N a b D) N)
      (ap2 logF (logClock p N x y E) N) two (unit p) := by
  let s := logClock p N a b D
  let t := logClock p N x y E
  have raw := GaussianNameEquivalence.point_at logF N s t (log_regular N hN)
  have hs : Γ ⊢[PRAAx] le (unit p) (unit s) := GaussianExponentialReference.unit_monotone (le_add_right _ _)
  have ht : Γ ⊢[PRAAx] le (unit p) (unit t) := GaussianExponentialReference.unit_monotone (le_add_right _ _)
  exact distance_radius_mono _ _ _ _ _ _ (positive_product _ _ (unit_positive s) (unit_positive t)) (unit_positive p)
    (by ipra_le 𝔞 (unit t)*sl hs+𝔞 (unit s)*sl ht) raw

private theorem exponent_distance (N p S U K j R : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hR : Γ ⊢[PRAAx] bounded (coefficient U (quo j K) S) R one) :
    let Z := GaussianNameBounds.U logF N
    Γ ⊢[PRAAx] distanceBounded (ap2 exponentF p (exponentData N (K*U) j (K*S)))
      (ap2 exponentF p (exponentData N U (quo j K) S)) (Z*unit p+(two*R)*S) (S*unit p) := by
  let Z := GaussianNameBounds.U logF N
  let D := S*unit p
  let s := logClock p N (K*U) j (K*S)
  let t := logClock p N U (quo j K) S
  let a := coefficient (K*U) j (K*S)
  let b := coefficient U (quo j K) S
  let u := ap2 logF s N
  let v := ap2 logF t N
  have hP := unit_positive (Γ := Γ) p
  have hD : Γ ⊢[PRAAx] le one D := positive_product _ _ hS hP
  have hc : Γ ⊢[PRAAx] distanceBounded a b (unit p) D :=
    distance_radius_mono _ _ _ _ _ _ hS hD
      (le_congr (one_mul _).eqSymm (mul_comm _ _) (le_refl D)) (coefficient_distance S U K j hS hK)
  have hl : Γ ⊢[PRAAx] distanceBounded u v (two*S) D :=
    distance_radius_mono _ _ _ _ _ _ hP hD
      (le_of_eq_add (d := zero) (by dsimp only [D]; ipra_ring))
      (log_clocks_distance N p (K*U) j (K*S) U (quo j K) S hN)
  have product := GaussianNameArithmetic.product_distance a b u v (unit p) (two*S) D Z R hD hc hl
    (GaussianNameBounds.sample_bound logF N s (log_regular N hN)) hR
  exact distance_congr ((GaussianRationalPowerAlgebra.qmul_commutative a u).eqTrans
      (exponent_query p N (K*U) j (K*S)).eqSymm)
    ((GaussianRationalPowerAlgebra.qmul_commutative b v).eqTrans (exponent_query p N U (quo j K) S).eqSymm)
    (by ipra_ring) (.eqRefl _) product

theorem phase_envelope (N S U K j R : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hR : Γ ⊢[PRAAx] bounded (coefficient U (quo j K) S) R one) :
    Γ ⊢[PRAAx] GaussianFastValueCut.rawEnvelope exponentDifferenceF
      (exponentDifferenceData N (K*U) j (K*S) N U (quo j K) S)
      (GaussianNameBounds.U logF N) S (two*R+num 6) := by
  refine .allI ?_
  let s (z : PTm n) := Syn.shift z
  let Δ := Γ.map Fm.shift
  let p : PTm (n+1) := var 0
  have hR' : Δ ⊢[PRAAx] bounded (coefficient (s U) (quo (s j) (s K)) (s S)) (s R) one := by
    simpa only [Δ,s,Fm.shift,Syn.shift,GaussianRationalMetric.subst_bounded,ComplexPhase.subst_coefficient,
      quo,subst_ap2,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using hR.shift
  have hN' : Δ ⊢[PRAAx] le one (s N) := Order.shift_one_le hN
  have hS' : Δ ⊢[PRAAx] le one (s S) := Order.shift_one_le hS
  have d := exponent_distance (s N) p (s S) (s U) (s K) (s j) (s R) hN' hS' (Order.shift_one_le hK) hR'
  simpa only [Δ,s,p,Syn.shift,PTm.subst_mul,PTm.subst_add,PTm.subst_num,quo,subst_ap2,
    subst_exponentDifferenceData,GaussianNameBounds.subst_U,two,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
    using exponentDifference_bound p (s N) (s K*s U) (s j) (s K*s S) (s N) (s U) (quo (s j) (s K)) (s S)
      (GaussianNameBounds.U logF (s N)) (s S) (two*s R) hN' hN' hS' d

/-- For the original signed phase sampler, the leading change is
proportional to the coarse cell width. The two separate sample clocks
pay the remaining approximation errors. -/
theorem phase_cell_distance (p t N S U K j H : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S) (hK : Γ ⊢[PRAAx] le one K)
    (hj : Γ ⊢[PRAAx] lt j (K*(two*U))) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hlog : Γ ⊢[PRAAx] le (GaussianNameBounds.U logF N) S) :
    Γ ⊢[PRAAx] distanceBounded (sample t N (K*U) j (K*S)) (sample p N U (quo j K) S)
      (num 9*GaussianNameBounds.U logF N*unit t*unit p+S*(unit t+unit p)) (S*unit t*unit p) := by
  have hj' := le_of_lt (Division.quo_lt_of_lt_mul (Common.pos_of_one_le hK) hj)
  have hab : Γ ⊢[PRAAx] le (ad U (quo j K)) ((num 3*H)*S) := by
    have l := le_trans (LeanProofs.IPRA.Probability.RepresentedExpectation.ad_le_add U (quo j K))
      (add_le_add_left U hj')
    have e : Γ ⊢[PRAAx] U+two*U ≐ num 3*U := by ipra_ring
    exact le_trans (le_congr (.eqRefl _) e l)
      (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (num 3) hU))
  have hR := coefficient_bound U (quo j K) S (num 3*H) hS hab
  exact sample_of_difference_envelope t p N (K*U) j (K*S) N U (quo j K) S
    (GaussianNameBounds.U logF N) S (two*(num 3*H)+num 6) hN (.andI hN hS) hS hlog
    (phase_envelope N S U K j (num 3*H) hN hS hK hR)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVerticalPhaseMesh
