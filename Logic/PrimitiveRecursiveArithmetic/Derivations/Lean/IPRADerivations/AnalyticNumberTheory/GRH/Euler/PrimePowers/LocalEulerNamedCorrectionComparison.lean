import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelNamedFactorTable
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.LocalEulerRawPrimeComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.LocalEulerTableClock

/-!
# Pointwise comparison for the stored Euler correction

The sampled correction name and the literal report observation use
the same raw prime sample as an intermediate. At the common table
clock, the unit test retains the original observation at every
selected prime slot with the near-unit character bound.
-/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LocalEulerNamedCorrectionComparison

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB inst2_e)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP_01 prime_of_isP)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (qone)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_mono_same)
open GaussianCoefficientNameBounds (unit unit_positive)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open ChangedLevelCharacterSamples (sample)
open ChangedLevelEulerFactorName (factor_against_name)
open ChangedLevelNamedFactorTable (namedSample table table_factor_at)
open GeneratedExponentTables (count)
open LocalEulerExponentialRetiming (observationClock)
open LocalEulerObservationTable (retainedTable)
open LocalEulerRawPrimeComparison (retained_slot_against_raw unit_retained_slot_eq)
open LocalEulerTableClock (tableClock clock_at floor_le)
open RawCharacterRealWeightAgreement (rawClock)
open GaussianEulerCorrection (factor factor_active factor_inactive mask_cases)
open GaussianEulerCorrectionUnitSamples (unitSamples)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The cost of the original table comparison plus the local name comparison. -/
def rowCost : PTm n := ChangedLevelEulerFactorName.cost+pw (num 3) (num 8)*num 17

ipra_subst rowCost [ChangedLevelEulerFactorName.subst_cost, pw, subst_ap2, PTm.subst_num]

/-- Compare the actual named Euler factor to one minus the original retained
table entry, both observed at the same requested accuracy. -/
theorem name_against_retained_slot (q ordinal p K s Q S H i j N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (ht : Γ ⊢[PRAAx] lt N (succ Q)) (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S)
    (hi : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*H*S))
    (hK : Γ ⊢[PRAAx] le (rawClock p S) K)
    (hClock : Γ ⊢[PRAAx] le (observationClock p N S H i j) s)
    (hRootClock : Γ ⊢[PRAAx] le (phasePrecisionFloor p) (s+two)) :
    Γ ⊢[PRAAx] distanceBounded (namedSample p q ordinal N i S j (S*H) S)
      (qsub qone (entry (retainedTable q ordinal s Q S H i j) N)) rowCost (unit p) := by
  let X := ChangedLevelPrimeFactor.primeSample q ordinal (s+two) K p N i S j (S*H) S
  let Y := entry (retainedTable q ordinal s Q S H i j) N
  have hD := unit_positive (Γ := Γ) p
  have source : Γ ⊢[PRAAx] ChangedLevelEulerFactorName.source q ordinal N S S :=
    .andI (Common.one_le_of_pos hq) (.andI ho (.andI hN (.andI hS hS)))
  have fromName : Γ ⊢[PRAAx] distanceBounded (namedSample p q ordinal N i S j (S*H) S) (qsub qone X)
      ChangedLevelEulerFactorName.cost (unit p) :=
    distance_symmetric _ _ _ _ hD
      (factor_against_name p q ordinal N i S j (S*H) S (s+two) K p source hRootClock (le_refl p) hK)
  have raw := retained_slot_against_raw q ordinal p K s Q S H i j N hq ho ht hN hS hi hj hK hClock
  have fromRaw := GaussianFastValueCut.distance_difference_same qone X qone Y zero
    (pw (num 3) (num 8)*num 17) (unit p) hD (distance_refl_zero qone _ hD)
    (distance_symmetric _ _ _ _ hD raw)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by unfold rowCost; ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hD fromName fromRaw)

theorem scheduled_name_against_slot (q ordinal p K Q S H i j F N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (ht : Γ ⊢[PRAAx] lt N (succ Q)) (hN : Γ ⊢[PRAAx] le one N) (hS : Γ ⊢[PRAAx] le one S)
    (hi : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*H*S))
    (hK : Γ ⊢[PRAAx] le (rawClock p S) K) (hFloor : Γ ⊢[PRAAx] le (phasePrecisionFloor p) (F+two)) :
    let s := tableClock p Q S H i j F
    Γ ⊢[PRAAx] distanceBounded (namedSample p q ordinal N i S j (S*H) S)
      (qsub qone (entry (retainedTable q ordinal s Q S H i j) N)) rowCost (unit p) := by
  exact name_against_retained_slot q ordinal p K _ Q S H i j N hq ho ht hN hS hi hj hK
    (clock_at p Q S H i j F N ht)
    (le_trans hFloor (add_le_add_right two (floor_le p Q S H i j F)))

private theorem selected_prime {Q N : PTm n} (h : Γ ⊢[PRAAx] inst2 eB N Q ≐ one) :
    Γ ⊢[PRAAx] le two N := by
  refine .orE (isP_01 N) ?_ (prime_of_isP Prf.hyp0).andE₁
  have off : (LeanProofs.IPRA.AnalyticNumberTheory.Valuation.isP N ≐ zero) :: Γ ⊢[PRAAx] inst2 eB N Q ≐ zero := by
    rw [inst2_e]
    exact mul_eq_zero_of_left Prf.hyp0
  exact succ_ne_zero' _ (h.wk.eqSymm.eqTrans off)

/-- At every actual correction slot, compare the named-table factor
and the stored-report factor. At selected prime slots the original
report entry is used verbatim by its unit checker. -/
theorem scheduled_correction_factor (q m Q ordinal p K S H i j F N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ q*m)
    (ho : Γ ⊢[PRAAx] lt ordinal (count q)) (ht : Γ ⊢[PRAAx] lt N (succ Q))
    (hS : Γ ⊢[PRAAx] le one S) (hi : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*H*S))
    (hK : Γ ⊢[PRAAx] le (rawClock p S) K) (hp : Γ ⊢[PRAAx] le (num 23) p)
    (hGuard : Γ ⊢[PRAAx] le S (num 8*i)) (hFloor : Γ ⊢[PRAAx] le (phasePrecisionFloor p) (F+two))
    (hChar : let s := tableClock p Q S H i j F
      Γ ⊢[PRAAx] bounded (sample q ordinal (s+two) N) (num 65) (num 64)) :
    let s := tableClock p Q S H i j F
    let Z := table p q m ordinal i S j (S*H) S
    let W := retainedTable q ordinal s Q S H i j
    Γ ⊢[PRAAx] distanceBounded
      (factor Q N (entry Z N)) (factor Q N (entry (unitSamples Q W) N)) rowCost (unit p) := by
  let s := tableClock p Q S H i j F
  let Z := table p q m ordinal i S j (S*H) S
  let W := retainedTable q ordinal s Q S H i j
  have hD := unit_positive (Γ := Γ) p
  refine .orE (mask_cases Q N) ?_ ?_
  · let Δ := (inst2 eB N Q ≐ zero) :: Γ
    have off : Δ ⊢[PRAAx] inst2 eB N Q ≐ zero := Prf.hyp0
    exact distance_congr (factor_inactive Q N (entry Z N) off).eqSymm
      (factor_inactive Q N (entry (unitSamples Q W) N) off).eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same hD.wk (zero_le rowCost) (distance_refl_zero qone _ hD.wk))
  · let Δ := (inst2 eB N Q ≐ one) :: Γ
    have on : Δ ⊢[PRAAx] inst2 eB N Q ≐ one := Prf.hyp0
    have prime := selected_prime on
    have positive := le_trans (le_succ_self one) prime
    have named := (factor_active Q N (entry Z N) on).eqTrans
      (table_factor_at p q m ordinal i S j (S*H) S N (lt_congr (.eqRefl _) (congrSucc hQ.wk) ht.wk))
    have unclipped := unit_retained_slot_eq q ordinal p K s Q S H i j N hq.wk ho.wk ht.wk prime hS.wk
      hi.wk hj.wk hK.wk (clock_at p Q S H i j F N ht.wk) hGuard.wk hp.wk hChar.wk
    have stored := (factor_active Q N (entry (unitSamples Q W) N) on).eqTrans
      (qsub_congr (.eqRefl qone) unclipped)
    exact distance_congr named.eqSymm stored.eqSymm (.eqRefl _) (.eqRefl _)
      (scheduled_name_against_slot q ordinal p K Q S H i j F N hq.wk ho.wk ht.wk positive
        hS.wk hi.wk hj.wk hK.wk hFloor.wk)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LocalEulerNamedCorrectionComparison
