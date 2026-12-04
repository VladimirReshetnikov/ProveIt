import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootUnitReserve
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.LocalEulerRawPrimeComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.LocalEulerTableClock

/-!
# Unchanged Euler samples at one computed table precision

The generated character digit supplies the root bound. Taking a
running maximum of the actual local query clocks and imposing the
root precision floor makes the unit checker retain the original data.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LocalEulerScheduledUnit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bounded_product bound_congr)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GeneratedExponentTables (count block block_entry)
open StandardGaussianFiniteFolds (naturalPoint)
open ChangedLevelCharacterSamples (sample)
open LocalEulerObservationTable (retainedTable subst_retainedTable)
open LocalEulerRawPrimeComparison (unit_retained_slot_eq)
open LocalEulerTableClock (tableClock clock_at floor_le subst_tableClock)
open RawCharacterRealWeightAgreement (rawClock)
open CharacterRootUnitReserve (root_sample_unit_reserve)
open GaussianEulerCorrectionUnitSamples (unitSamples unitCorrection subst_unitSamples)
open GaussianEulerCorrection (correction correction_congr_active active_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original retained character observation lies within radius
65/64, including when its unit bit masks the value to zero. -/
theorem sample_unit_reserve (q ordinal c N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) :
    Γ ⊢[PRAAx] bounded (sample q ordinal c N) (num 65) (num 64) := by
  let T := entry (block q) ordinal
  let h := fstT T
  let d := entry (sndT T) (rem N q)
  let b := monus one (eqb d zero)
  have order : Γ ⊢[PRAAx] h ≐ RawExponentTableProgram.totientT q :=
    (congrFst (block_entry q ordinal ho)).eqTrans (fst_pair _ _)
  have hh : Γ ⊢[PRAAx] le one h :=
    le_congr (.eqRefl _) order.eqSymm (Common.one_le_of_pos (AnalyticNumberTheory.Order.phi_pos hq))
  have hd : Γ ⊢[PRAAx] le (monus d one) h :=
    le_of_lt (RetainedCharacterCycle.packet_exponent_lt q ordinal (rem N q) hq ho (rem_lt' hq N))
  have hMask : Γ ⊢[PRAAx] bounded (naturalPoint b) one one :=
    bounded_radius_mono_one (Common.monus_le_self _ _) (CharacterPiRadius.natural_point_bounded b)
  have h64 : Γ ⊢[PRAAx] le one (num 64) := le_of_eq_add (d := num 63) (by ipra_ring)
  exact bound_congr (.eqRefl _) (one_mul _) (one_mul _)
    (bounded_product _ _ _ _ _ _ (le_refl one) h64 hMask
      (root_sample_unit_reserve c h (monus d one) hh hd hc))

/-- This original retained slot is selected verbatim by the unit check
at the one common computed table precision. -/
theorem scheduled_unit_slot_eq (q ordinal p K Q S H i j N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (ht : Γ ⊢[PRAAx] lt N (succ Q)) (hN : Γ ⊢[PRAAx] le two N) (hS : Γ ⊢[PRAAx] le one S)
    (hi : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*H*S))
    (hK : Γ ⊢[PRAAx] le (rawClock p S) K) (hGuard : Γ ⊢[PRAAx] le S (num 8*i))
    (hp : Γ ⊢[PRAAx] le (num 23) p) :
    let s := tableClock p Q S H i j (num 550)
    Γ ⊢[PRAAx] entry (unitSamples Q (retainedTable q ordinal s Q S H i j)) N ≐
      entry (retainedTable q ordinal s Q S H i j) N := by
  let s := tableClock p Q S H i j (num 550)
  have hRoot : Γ ⊢[PRAAx] le (num 552) (s+two) :=
    le_congr (by ipra_ring) (.eqRefl _) (add_le_add₂ (floor_le p Q S H i j (num 550)) (le_refl two))
  exact unit_retained_slot_eq q ordinal p K s Q S H i j N hq ho ht hN hS hi hj hK
    (clock_at p Q S H i j (num 550) N ht) hGuard hp (sample_unit_reserve q ordinal (s+two) N hq ho hRoot)

/-- At the common report clock the original correction fold is exactly
the one with the unit clip, since all selected slots pass the check. -/
theorem scheduled_unit_correction_eq (q ordinal p K Q S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hi : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*H*S))
    (hK : Γ ⊢[PRAAx] le (rawClock p S) K) (hGuard : Γ ⊢[PRAAx] le S (num 8*i))
    (hp : Γ ⊢[PRAAx] le (num 23) p) :
    let Z := retainedTable q ordinal (tableClock p Q S H i j (num 550)) Q S H i j
    Γ ⊢[PRAAx] unitCorrection Q Z ≐ correction Q Z := by
  unfold unitCorrection
  apply correction_congr_active
  refine .allI (.impI (.impI ?_))
  let sh (x : PTm n) := Syn.shift x
  let N : PTm (n+1) := var 0
  let Δ := (inst2 eB N (sh Q) ≐ one) :: lt N (succ (sh Q)) :: Γ.map Fm.shift
  have hq' : Δ ⊢[PRAAx] sh q ≐ succ (pred (sh q)) := by
    simpa only [sh,Syn.shift,Fm.shift,Fm.subst_eq,ConciseIPRA.PTm.subst_succ,PTm.subst_pred] using hq.shift.wk.wk
  have ho' : Δ ⊢[PRAAx] lt (sh ordinal) (count (sh q)) := by
    simpa only [sh,Syn.shift,Fm.shift,subst_lt,GeneratedExponentTables.subst_count] using ho.shift.wk.wk
  have ht : Δ ⊢[PRAAx] lt N (succ (sh Q)) := Prf.hyp1
  have hS' : Δ ⊢[PRAAx] le one (sh S) := (Order.shift_one_le hS).wk.wk
  have hi' : Δ ⊢[PRAAx] le (sh i) (num 4*sh S) := by
    simpa only [sh,Syn.shift,PTm.subst_mul,PTm.subst_num] using (Order.shift_le hi).wk.wk
  have hj' : Δ ⊢[PRAAx] le (sh j) (two*sh H*sh S) := by
    simpa only [sh,Syn.shift,PTm.subst_mul,two,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
      (Order.shift_le hj).wk.wk
  have hK' : Δ ⊢[PRAAx] le (rawClock (sh p) (sh S)) (sh K) := by
    simpa only [sh,Syn.shift,rawClock,RawCharacterRealWeightAgreement.comparisonBit,
      GaussianFastValueCut.subst_exponent,PTm.subst_mul,ConciseIPRA.PTm.subst_succ] using (Order.shift_le hK).wk.wk
  have hGuard' : Δ ⊢[PRAAx] le (sh S) (num 8*sh i) := by
    simpa only [sh,Syn.shift,PTm.subst_mul,PTm.subst_num] using (Order.shift_le hGuard).wk.wk
  have hp' : Δ ⊢[PRAAx] le (num 23) (sh p) := by
    simpa only [sh,Syn.shift,PTm.subst_num] using (Order.shift_le hp).wk.wk
  simpa only [Δ,N,sh,Syn.shift,subst_unitSamples,subst_retainedTable,subst_tableClock,PTm.subst_num,
    ConciseIPRA.PTm.subst_succ] using
    scheduled_unit_slot_eq (sh q) (sh ordinal) (sh p) (sh K) (sh Q) (sh S) (sh H) (sh i) (sh j) N
      hq' ho' ht (active_prime (sh Q) N Prf.hyp0) hS' hi' hj' hK' hGuard' hp'

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LocalEulerScheduledUnit
