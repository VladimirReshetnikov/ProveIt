import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.LocalEulerNamedCorrectionComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.LocalEulerScheduledUnit

/-!
# A common clock for the named and stored Euler correction tables

On the report strip, the shared table precision pays the local
exponential queries and the character root floor. The actual raw
weight query is used in the pointwise comparison at every slot.
-/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LocalEulerScheduledCorrection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianEulerCorrection (factor subst_factor)
open GaussianEulerCorrectionUnitSamples (unitSamples subst_unitSamples)
open CharacterRootPhaseCutoffs (phasePrecisionFloor subst_phasePrecisionFloor)
open GeneratedExponentTables (count subst_count)
open LocalEulerObservationTable (retainedTable subst_retainedTable)
open LocalEulerTableClock (tableClock floor_le subst_tableClock)
open LocalEulerNamedCorrectionComparison (rowCost subst_rowCost scheduled_correction_factor)
open LocalEulerScheduledUnit (sample_unit_reserve)
open RawCharacterRealWeightAgreement (rawClock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At precision at least 23 this floor is at least 550 and dominates
the requested character precision. -/
def floor (p : PTm n) : PTm n := succ (phasePrecisionFloor p)

def clock (p Q S H i j : PTm n) : PTm n := tableClock p Q S H i j (floor p)

def namedTable (p q m ordinal S H i j : PTm n) : PTm n :=
  ChangedLevelNamedFactorTable.table p q m ordinal i S j (S*H) S

def storedTable (p q Q ordinal S H i j : PTm n) : PTm n :=
  unitSamples Q (retainedTable q ordinal (clock p Q S H i j) Q S H i j)

ipra_subst floor
ipra_subst clock [subst_tableClock]
ipra_subst namedTable [ChangedLevelNamedFactorTable.subst_table]
ipra_subst storedTable

theorem floor_root (p : PTm n) (hp : Γ ⊢[PRAAx] le (num 23) p) :
    Γ ⊢[PRAAx] le (num 550) (floor p) :=
  le_congr (by ipra_ring) (by unfold floor phasePrecisionFloor; ipra_ring)
    (add_le_add_right (num 527) hp)

theorem floor_phase (p : PTm n) : Γ ⊢[PRAAx] le (phasePrecisionFloor p) (floor p) :=
  le_succ_self _

theorem clock_root (p Q S H i j : PTm n) (hp : Γ ⊢[PRAAx] le (num 23) p) :
    Γ ⊢[PRAAx] le (num 552) (clock p Q S H i j+two) := by
  have h : Γ ⊢[PRAAx] le (num 550) (clock p Q S H i j) :=
    le_trans (floor_root p hp) (floor_le p Q S H i j (floor p))
  exact le_congr (by ipra_ring) (.eqRefl _) (add_le_add_right two h)

/-- The two literal correction factors at one slot of their stored
tables, at the computed common report clock. -/
theorem slot_compare (p q m Q ordinal S H i j N : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ q*m)
    (ho : Γ ⊢[PRAAx] lt ordinal (count q)) (ht : Γ ⊢[PRAAx] lt N (succ Q))
    (hS : Γ ⊢[PRAAx] le one S) (hi : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*H*S))
    (hGuard : Γ ⊢[PRAAx] le S (num 8*i)) (hp : Γ ⊢[PRAAx] le (num 23) p) :
    Γ ⊢[PRAAx] distanceBounded
      (factor Q N (entry (namedTable p q m ordinal S H i j) N))
      (factor Q N (entry (storedTable p q Q ordinal S H i j) N)) rowCost (unit p) :=
  scheduled_correction_factor q m Q ordinal p (rawClock p S) S H i j (floor p) N hq hQ ho ht hS hi hj
    (le_refl _) hp hGuard (le_trans (floor_phase p) (le_add_right (floor p) two))
    (sample_unit_reserve q ordinal (clock p Q S H i j+two) N hq ho (clock_root p Q S H i j hp))

/-- Every slot through the inclusive modulus satisfies the comparison
between the actual factors of the two finite correction folds. -/
def slotComparison (p q m Q ordinal S H i j : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift (succ Q)) ⟶
    distanceBounded
      (factor (Syn.shift Q) (var 0) (entry (Syn.shift (namedTable p q m ordinal S H i j)) (var 0)))
      (factor (Syn.shift Q) (var 0) (entry (Syn.shift (storedTable p q Q ordinal S H i j)) (var 0)))
      rowCost (unit (Syn.shift p)))

ipra_subst slotComparison [Syn.subst_shift, Syn.shift_subst, Syn.shift, Syn.subst_subst]

theorem all_slots_compare (p q m Q ordinal S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hQ : Γ ⊢[PRAAx] Q ≐ q*m)
    (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hi : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*H*S))
    (hGuard : Γ ⊢[PRAAx] le S (num 8*i)) (hp : Γ ⊢[PRAAx] le (num 23) p) :
    Γ ⊢[PRAAx] slotComparison p q m Q ordinal S H i j := by
  refine .allI (.impI ?_)
  let sh (u : PTm n) := Syn.shift u
  let N : PTm (n+1) := var 0
  let Δ := lt N (sh (succ Q)) :: Γ.map Fm.shift
  have hQ' : Δ ⊢[PRAAx] sh Q ≐ sh q*sh m := by
    simpa only [Δ,sh,Syn.shift,PTm.subst_mul] using (Order.shift_eq hQ).wk (ψ := lt N (sh (succ Q)))
  have ho' : Δ ⊢[PRAAx] lt (sh ordinal) (count (sh q)) := by
    simpa only [Δ,sh,Syn.shift,subst_count] using (Order.shift_lt ho).wk (ψ := lt N (sh (succ Q)))
  have ht' : Δ ⊢[PRAAx] lt N (succ (sh Q)) := by
    simpa only [Δ,sh,Syn.shift,ConciseIPRA.PTm.subst_succ] using (Prf.hyp0 : Δ ⊢[PRAAx] lt N (sh (succ Q)))
  have hS' : Δ ⊢[PRAAx] le one (sh S) := by
    simpa only [Δ,sh,Syn.shift,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
      (Order.shift_le hS).wk (ψ := lt N (sh (succ Q)))
  have hi' : Δ ⊢[PRAAx] le (sh i) (num 4*sh S) := by
    simpa only [Δ,sh,Syn.shift,PTm.subst_mul,PTm.subst_num] using
      (Order.shift_le hi).wk (ψ := lt N (sh (succ Q)))
  have hj' : Δ ⊢[PRAAx] le (sh j) (two*sh H*sh S) := by
    simpa only [Δ,sh,Syn.shift,PTm.subst_mul,two,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
      (Order.shift_le hj).wk (ψ := lt N (sh (succ Q)))
  have hGuard' : Δ ⊢[PRAAx] le (sh S) (num 8*sh i) := by
    simpa only [Δ,sh,Syn.shift,PTm.subst_mul,PTm.subst_num] using
      (Order.shift_le hGuard).wk (ψ := lt N (sh (succ Q)))
  have hp' : Δ ⊢[PRAAx] le (num 23) (sh p) := by
    simpa only [Δ,sh,Syn.shift,PTm.subst_num] using (Order.shift_le hp).wk (ψ := lt N (sh (succ Q)))
  simpa only [Δ,sh,N,Syn.shift,subst_namedTable,subst_storedTable] using
    slot_compare (sh p) (sh q) (sh m) (sh Q) (sh ordinal) (sh S) (sh H) (sh i) (sh j) N
      (Common.pos_shift hq).wk hQ' ho' ht' hS' hi' hj' hGuard' hp'

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LocalEulerScheduledCorrection
