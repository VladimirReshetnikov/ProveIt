import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterRightStripTail
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorRightEdgeMargin
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.GeneratedVertexNormSamples
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalWeightedApartness

/-! # A fixed margin at the original retained right strip -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorRightStripMargin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_radius_mono)
open GaussianRationalReciprocal (qone)
open GeneratedExponentTables (count)
open GeneratedVertexNormSamples (values)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedTaylorRightEdgeMargin (stored_against_raw lower_of_near_unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def head (s q ordinal S H i j : PTm n) : PTm n :=
  let t := num 16*RawCharacterStridedName.stage s q H (num 16)
  let p := RawCharacterPrecision.cutoffClock q t
  let c := RetainedCharacterDyadicCycle.cycleSamplePrecision q p
  let K := RawCharacterWeightPrecision.weightClock q t
  ChangedLevelPrimeFactor.primeSample q ordinal c K p one i S j (S*H) S

def value (q ordinal J k S H i j : PTm n) :=
  entry (values q J k (centeredVertex J S H i j)) (succ ordinal)

/-- The literal stored Taylor value is within three quarters of one
at every sufficiently late stage of the right-strip evaluation. -/
theorem stored_near_unit (r q ordinal J k S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hleft : Γ ⊢[PRAAx] le (two*S) i)
    (hright : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hr : Γ ⊢[PRAAx] le (num 8) r)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock r) k) :
    Γ ⊢[PRAAx] distanceBounded (value q ordinal J k S H i j) qone (num 3) (num 4) := by
  let s := r+num 26
  let rawF := RawCharacterStridedName.nameF
  let y := RawCharacterStridedName.data q ordinal i S j (S*H) S H (num 16)
  let V := ap2 rawF s y
  let A := value q ordinal J k S H i j
  have leftGuard : Γ ⊢[PRAAx] le S (num 32*i) :=
    le_trans (le_trans (le_of_eq_add (d := S) (by ipra_ring)) hleft)
      (le_of_eq_add (d := num 31*i) (by ipra_ring))
  have hraw : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal i S j (S*H) S H (num 16) :=
    .andI hq (.andI ho (.andI hS (.andI (le_congr (.eqRefl _) (by ipra_ring) leftGuard) (.andI hS
      (.andI (RetainedWideVertexAgreement.vertex_ordinate_bound S H j hS hj) (Common.one_le_succ (num 15)))))))
  have hh : Γ ⊢[PRAAx] head s q ordinal S H i j ≐ qone :=
    ChangedLevelPrimeIdentity.prime_sample_one q ordinal _ _ _ i S j (S*H) S (Common.pos_of_one_le hq) ho
  have raw : Γ ⊢[PRAAx] distanceBounded V qone (num 425) (num 576) :=
    distance_congr (.eqRefl _) hh (.eqRefl _) (.eqRefl _)
      (RawCharacterRightStripTail.named_against_first s q ordinal i S j (S*H) S H (num 16)
        hraw hleft (le_add_left (num 26) r))
  have near := stored_against_raw r s q ordinal J k S H i j hq ho hS leftGuard hright hj hJ
    (le_add_right r (num 26)) hk
  have h2304 : Γ ⊢[PRAAx] le one (num 2304) := Common.one_le_succ (num 2303)
  have hr256 : Γ ⊢[PRAAx] le (num 256) (unit r) :=
    le_congr (pw_numeral 2 8) (.eqRefl _) (GaussianExponentialReference.unit_monotone hr)
  have a := distance_radius_mono A V (num 3) (unit r) (num 27) (num 2304) (unit_positive r) h2304
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 27) hr256)) near
  have b := distance_radius_mono V qone (num 425) (num 576) (num 1700) (num 2304)
    (Common.one_le_succ (num 575)) h2304 (le_of_eq_add (d := zero) (by ipra_ring)) raw
  exact distance_radius_mono A qone (num 27+num 1700) (num 2304) (num 3) (num 4) h2304
    (Common.one_le_succ (num 3)) (le_of_eq_add (d := num 4) (by ipra_ring))
    (distance_triangle_same A V qone _ _ _ h2304 a b)

/-- The original stored nonprincipal Taylor value has norm at least one
quarter at each right-strip vertex with the stated report height. -/
theorem stored_lower (r q ordinal J k S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hleft : Γ ⊢[PRAAx] le (two*S) i)
    (hright : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hr : Γ ⊢[PRAAx] le (num 8) r)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock r) k) :
    Γ ⊢[PRAAx] GaussianRationalLowerBounds.lower (value q ordinal J k S H i j) one (num 4) := by
  exact lower_of_near_unit _ (stored_near_unit r q ordinal J k S H i j hq ho hS hleft hright hj hJ hr hk)

theorem stored_lower_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    ((le one (var 1) ⋏ lt (var 2) (count (var 1)) ⋏ le one (var 5) ⋏
      le (two*var 5) (var 7) ⋏ le (var 7) (num 4*var 5) ⋏
      le (var 8) (two*(var 5*var 6)) ⋏ le (var 6) (var 3+num 8) ⋏ le (num 8) (var 0) ⋏
      le (RetainedTaylorEvaluationName.clock (var 0)) (var 4)) ⟶
    GaussianRationalLowerBounds.lower
      (value (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)) one (num 4)) :=
  closeUniv 9 (.impI (stored_lower _ _ _ _ _ _ _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorRightStripMargin
