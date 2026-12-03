import IPRADerivations.AnalyticNumberTheory.GRH.RawCharacterRightEdgeTail
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevelTaylorPrimeVertex
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevelPrimeIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.GeneratedVertexNormSamples
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalWeightedApartness

/-! # A fixed margin at the original retained right edge -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorRightEdgeMargin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_radius_mono distance_two_errors distance_symmetric)
open GaussianNameEquivalence (cross_at)
open GaussianRationalReciprocal (qone)
open GeneratedExponentTables (count)
open GeneratedVertexNormSamples (values values_succ)
open QuadraticRightBoxGrid (centeredVertex)
open ChangedLevelTaylorPrimeVertex (taylorF data taylor_source_at_vertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def head (s q ordinal S H j : PTm n) : PTm n :=
  let t := num 16*RawCharacterStridedName.stage s q H (num 16)
  let p := RawCharacterPrecision.cutoffClock q t
  let c := RetainedCharacterDyadicCycle.cycleSamplePrecision q p
  let K := RawCharacterWeightPrecision.weightClock q t
  ChangedLevelPrimeFactor.primeSample q ordinal c K p one (num 4*S) S j (S*H) S

def value (q ordinal J k S H j : PTm n) :=
  entry (values q J k (centeredVertex J S H (num 4*S) j)) (succ ordinal)

/-- Read the original stored Taylor value against an independently later
raw observation at the same report vertex. -/
theorem stored_against_raw (r s q ordinal J k S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hleft : Γ ⊢[PRAAx] le S (num 32*i))
    (hright : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hrs : Γ ⊢[PRAAx] le r s)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock r) k) :
    Γ ⊢[PRAAx] distanceBounded (entry (values q J k (centeredVertex J S H i j)) (succ ordinal))
      (ap2 RawCharacterStridedName.nameF s (RawCharacterStridedName.data q ordinal i S j (S*H) S H (num 16)))
      (num 3) (unit r) := by
  let z := centeredVertex J S H i j
  let x := data q ordinal J S H i j
  let rawF := RawCharacterStridedName.nameF
  let y := RawCharacterStridedName.data q ordinal i S j (S*H) S H (num 16)
  let U := ap2 taylorF r x
  let V := ap2 rawF s y
  let A := entry (values q J k z) (succ ordinal)
  have hx := taylor_source_at_vertex q ordinal J S H i j hq ho hS hleft hright hj hJ
  have cross := RetainedFullReportEvaluatorAgreement.cross_agreement_at_vertex
    q ordinal J S H i j hq ho hS hleft hright hj hJ
  have crossError : Γ ⊢[PRAAx] distanceBounded U V two (unit r) :=
    distance_two_errors U V _ _ _ (unit_positive r) (unit_positive s) (unit_positive r)
      (le_refl _) (GaussianExponentialReference.unit_monotone hrs) (cross_at taylorF rawF x y r s cross)
  have storedError : Γ ⊢[PRAAx] distanceBounded A U one (unit r) :=
    distance_congr (values_succ q J k z ordinal ho).eqSymm
      (RetainedTaylorEvaluationName.sample_at r q ordinal J z).eqSymm (.eqRefl _) (.eqRefl _)
      (RetainedTaylorEvaluationName.later_observation r k q ordinal J z hx hk)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same A U V _ _ _ (unit_positive r) storedError crossError)

/-- The literal stored Taylor value is within three quarters of one
at every sufficiently late stage of the right-edge evaluation. -/
theorem stored_near_unit (r q ordinal J k S H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hr : Γ ⊢[PRAAx] le (num 7) r)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock r) k) :
    Γ ⊢[PRAAx] distanceBounded (value q ordinal J k S H j) qone (num 3) (num 4) := by
  let i := num 4*S
  let s := r+num 26
  let rawF := RawCharacterStridedName.nameF
  let y := RawCharacterStridedName.data q ordinal i S j (S*H) S H (num 16)
  let V := ap2 rawF s y
  let A := value q ordinal J k S H j
  have hleft : Γ ⊢[PRAAx] le S (num 32*i) :=
    le_of_eq_add (d := num 127*S) (by dsimp only [i]; ipra_ring)
  have hraw : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal i S j (S*H) S H (num 16) :=
    .andI hq (.andI ho (.andI hS (.andI (le_congr (.eqRefl _) (by ipra_ring) hleft) (.andI hS
      (.andI (RetainedWideVertexAgreement.vertex_ordinate_bound S H j hS hj) (Common.one_le_succ (num 15)))))))
  have hh : Γ ⊢[PRAAx] head s q ordinal S H j ≐ qone :=
    ChangedLevelPrimeIdentity.prime_sample_one q ordinal _ _ _ i S j (S*H) S (Common.pos_of_one_le hq) ho
  have raw : Γ ⊢[PRAAx] distanceBounded V qone (num 17) (num 24) :=
    distance_congr (.eqRefl _) hh (.eqRefl _) (.eqRefl _)
      (RawCharacterRightEdgeTail.named_against_first s q ordinal i S j (S*H) S H (num 16)
        hraw (le_refl _) (le_add_left (num 26) r))
  have near := stored_against_raw r s q ordinal J k S H i j hq ho hS hleft (le_refl _) hj hJ
    (le_add_right r (num 26)) hk
  have h96 : Γ ⊢[PRAAx] le one (num 96) := Common.one_le_succ (num 95)
  have pay : Γ ⊢[PRAAx] le (num 96) (unit r) :=
    le_trans (le_congr (.eqRefl _) ((by ipra_ring : Γ ⊢[PRAAx] num 96+num 32 ≐ num 128).eqTrans
      (pw_numeral 2 7).eqSymm) (le_add_right (num 96) (num 32))) (GaussianExponentialReference.unit_monotone hr)
  have a := GaussianRationalDistanceOrder.distance_radius_mono_den h96 pay near
  have b := distance_radius_mono V qone (num 17) (num 24) (num 68) (num 96)
    (Common.one_le_succ (num 23)) h96 (le_of_eq_add (d := zero) (by ipra_ring)) raw
  exact distance_radius_mono A qone (num 3+num 68) (num 96) (num 3) (num 4) h96
    (Common.one_le_succ (num 3)) (le_of_eq_add (d := num 4) (by ipra_ring))
    (distance_triangle_same A V qone _ _ _ h96 a b)

theorem lower_of_near_unit (A : PTm n) (h : Γ ⊢[PRAAx] distanceBounded A qone (num 3) (num 4)) :
    Γ ⊢[PRAAx] GaussianRationalLowerBounds.lower A one (num 4) := by
  have h4 : Γ ⊢[PRAAx] le one (num 4) := Common.one_le_succ (num 3)
  have oneLower : Γ ⊢[PRAAx] GaussianRationalLowerBounds.lower (qone : PTm n) one one :=
    GaussianRationalLowerBounds.lower_from_representation qone ComplexLogarithmRemainder.oneCode one one one
      (le_refl _) (le_refl _) (GaussianRationalHorner.ofGaussian_represents _ _ (le_refl _))
      (le_congr (by ipra_ring) ((congrMul (one_mul one) ComplexLogarithmRemainder.normSq_one).eqTrans (one_mul _)).eqSymm
        (le_refl one))
  have near := distance_symmetric A qone (num 3) (num 4) h4
    h
  have lower := GaussianRationalWeightedApartness.lower_after_relative_error qone A one one (num 3)
    (le_refl one) (Common.one_le_succ (num 2)) oneLower
    (distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (by ipra_ring) near)
  exact GaussianRationalLowerBounds.lower_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) lower

/-- The original stored nonprincipal Taylor value has norm at least one
quarter at each right-edge vertex with the stated report height. -/
theorem stored_lower (r q ordinal J k S H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hr : Γ ⊢[PRAAx] le (num 7) r)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock r) k) :
    Γ ⊢[PRAAx] GaussianRationalLowerBounds.lower (value q ordinal J k S H j) one (num 4) := by
  exact lower_of_near_unit _ (stored_near_unit r q ordinal J k S H j hq ho hS hj hJ hr hk)

theorem stored_lower_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 8
    ((le one (var 1) ⋏ lt (var 2) (count (var 1)) ⋏ le one (var 5) ⋏
      le (var 7) (two*(var 5*var 6)) ⋏ le (var 6) (var 3+num 8) ⋏ le (num 7) (var 0) ⋏
      le (RetainedTaylorEvaluationName.clock (var 0)) (var 4)) ⟶
    GaussianRationalLowerBounds.lower (value (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)) one (num 4)) :=
  closeUniv 8 (.impI (stored_lower _ _ _ _ _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorRightEdgeMargin
