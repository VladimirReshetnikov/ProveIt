import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRealWeightDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCommonRowError

/-! The literal right-edge principal prefix and its normalized real anchor use the same phase observations. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightPrefixAnchor

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexPhase (sample)
open ComplexQuarticVariation (weight weightedPhase)
open CorrectedCharacterScheduledTail (body_at tableData subst_tableData)
open CorrectedCharacterWeightedTail (body)
open GaussianCoefficientNameBounds (bounded_radius_mono_one unit unit_positive subst_unit)
open GaussianDominantPairAlgebra (radius_bounded radius_congr)
open GaussianEulerIncompleteFactorialDenominator (radius_rescale)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianRationalRiemannRefinement (sum_distance)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Foundations.DemandClosure (maximum_left maximum_right)
open PrincipalRightRealWeightDifference (weightFloor subst_weightFloor)
open PrincipalTaylorCommonHead (unitSample unit_table_at unitTable subst_unitTable)
open PrincipalTaylorCommonRowError (rawHead)
open RawCharacterNamedRationalPower (weightSample weightCoordinate)
open RawCharacterRealWeightAgreement (rawClock raw_weight_against_later)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem anchor_weight_error (K p S N : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hN : Γ ⊢[PRAAx] le one N)
    (hK : Γ ⊢[PRAAx] le (weightFloor p one S) K) :
    Γ ⊢[PRAAx] distanceBounded (weight K (two*S) S N) (weight K two one N) (num 6) (unit p) := by
  have h1 := le_trans (maximum_left (Γ := Γ) (rawClock p one) (rawClock p (one*S))) hK
  have replace : Γ ⊢[PRAAx] rawClock p (one*S) ≐ rawClock p S := by
    refine congrAdd (congrSucc (congrMul (.eqRefl p) (one_mul S))) ?_
    ipra_congr (GaussianFastValueCut.normalizer (var 0) : PTm 1) with [one_mul S]
  have hS' : Γ ⊢[PRAAx] le (rawClock p S) K :=
    le_congr replace (.eqRefl _) (le_trans (maximum_right _ _) hK)
  have coord : Γ ⊢[PRAAx] weightCoordinate (two*S) S ≐ weightCoordinate two one :=
    (radius_congr (.eqRefl _) (one_mul S).eqSymm).eqTrans (radius_rescale two one S (le_refl one) hS)
  have samples : Γ ⊢[PRAAx] weightSample p N (two*S) S ≐ weightSample p N two one := by
    change Γ ⊢[PRAAx] ap2 RawCharacterNamedAnchorExponential.nameF p
      (RawCharacterNamedAnchorExponential.data N (weightCoordinate (two*S) S)) ≐
      ap2 RawCharacterNamedAnchorExponential.nameF p
        (RawCharacterNamedAnchorExponential.data N (weightCoordinate two one))
    ipra_congr (ap2 RawCharacterNamedAnchorExponential.nameF (var 0)
      (RawCharacterNamedAnchorExponential.data (var 1) (var 2)) : PTm 3) with [.eqRefl p,.eqRefl N,coord]
  have hu := unit_positive (Γ := Γ) p
  have high := raw_weight_against_later p p K N (two*S) S hN hS (le_refl p) hS'
  have low := distance_symmetric _ _ _ _ hu (raw_weight_against_later p p K N two one hN (le_refl one) (le_refl p) h1)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hu (distance_congr (.eqRefl _) samples (.eqRefl _) (.eqRefl _) high) low)

private theorem anchor_row_error (q K p S tpos tneg den N : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hN : Γ ⊢[PRAAx] le one N)
    (hden : Γ ⊢[PRAAx] le one den) (hK : Γ ⊢[PRAAx] le (weightFloor p one S) K) :
    Γ ⊢[PRAAx] distanceBounded (qmul (unitSample q N) (weightedPhase K p (two*S) S tpos tneg den N))
      (qmul (unitSample q N) (weightedPhase K p two one tpos tneg den N)) (num 18) (unit p) := by
  let U := unitSample q N
  let P := sample p N tpos tneg den
  have hU : Γ ⊢[PRAAx] bounded U one one :=
    bounded_radius_mono_one (Common.eqb_le_one _ _) (radius_bounded _ _ (le_refl one))
  have hP := ComplexPhaseMagnitude.sample_bound_three p N tpos tneg den (.andI hN hden)
  have cap := bound_congr (.eqRefl _) (one_mul _) (.eqRefl _) (bounded_product_one hU hP)
  have commute (W : PTm n) : Γ ⊢[PRAAx] qmul U (qmul W P) ≐ qmul (qmul U P) W :=
    (qmul_congr (.eqRefl U) (qmul_commutative W P)).eqTrans (GaussianReciprocalHorner.qmul_associative U P W).eqSymm
  exact distance_congr (commute _).eqSymm (commute _).eqSymm (by ipra_ring) (.eqRefl _)
    (distance_mul_left_one (unit_positive p) cap (anchor_weight_error K p S N hS hN hK))

/-- Normalize only the real coordinate in the original base prefix.
Both terms use exactly the same literal phases, index range and clocks. -/
theorem prefix_at_anchor (X q K p S tpos tneg den : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S)
    (hden : Γ ⊢[PRAAx] le one den) (hK : Γ ⊢[PRAAx] le (weightFloor p one S) K) :
    Γ ⊢[PRAAx] distanceBounded (rawHead X q K p (two*S) S tpos tneg den)
      (rawHead X q K p two one tpos tneg den) (X*num 18) (unit p) := by
  let x := tableData (unitTable q) q K p (two*S) S tpos tneg den
  let y := tableData (unitTable q) q K p two one tpos tneg den
  refine sum_distance body body X x y (num 18) (unit p) (unit_positive p) (.allI (.impI ?_))
  let s (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let Δ := lt i (s X) :: Γ.map Fm.shift
  let N := succ i
  have hs := (Order.shift_one_le hS).wk (ψ := lt i (s X))
  have hd := (Order.shift_one_le hden).wk (ψ := lt i (s X))
  have hq' := Common.pos_of_one_le ((Order.shift_one_le hq).wk (ψ := lt i (s X)))
  have hw : Δ ⊢[PRAAx] le (weightFloor (s p) one (s S)) (s K) := by
    simpa only [Δ,s,Syn.shift,subst_weightFloor,one,PTm.subst_succ,PTm.subst_zero] using (Order.shift_le hK).wk
  have read (a b : PTm (n+1)) : Δ ⊢[PRAAx]
      inst2 body i (tableData (unitTable (s q)) (s q) (s K) (s p) a b (s tpos) (s tneg) (s den)) ≐
      qmul (unitSample (s q) N) (weightedPhase (s K) (s p) a b (s tpos) (s tneg) (s den) N) :=
    (body_at (unitTable (s q)) (s q) (s K) (s p) a b (s tpos) (s tneg) (s den) i).eqTrans
      (qmul_congr (unit_table_at (s q) N hq') (.eqRefl _))
  simpa only [Δ,s,Syn.shift,x,y,subst_tableData,subst_unitTable,subst_unit,PTm.subst_num,
    PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero] using
    distance_congr (read (two*s S) (s S)).eqSymm (read two one).eqSymm (.eqRefl _) (.eqRefl _)
      (anchor_row_error (s q) (s K) (s p) (s S) (s tpos) (s tneg) (s den) N hs (Common.one_le_succ _) hd hw)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightPrefixAnchor
