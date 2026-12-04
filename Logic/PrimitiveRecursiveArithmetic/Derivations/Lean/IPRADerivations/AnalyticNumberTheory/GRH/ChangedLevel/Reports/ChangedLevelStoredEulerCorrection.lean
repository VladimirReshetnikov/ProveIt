import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelNamedTableBounds
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelTaylorQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.LocalEulerScheduledCorrection

/-! # Compare the regular quotient correction with its original stored table -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelStoredEulerCorrection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den)
open GaussianEulerCorrection (correction correction_distance unit_factor_bounds factorDistances)
open GeneratedExponentTables (count)
open LocalEulerNamedCorrectionComparison (rowCost)
open LocalEulerScheduledCorrection (namedTable storedTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def precision (r q Q : PTm n) : PTm n := ChangedLevelCorrectionName.clock r q (quo Q q)

def stored (r q Q ordinal S H i j : PTm n) : PTm n :=
  correction Q (storedTable (precision r q Q) q Q ordinal S H i j)

def cost (Q : PTm n) : PTm n :=
  (succ Q*pw ChangedLevelEulerFactorName.radius (succ Q))*rowCost

private theorem radius_two : Γ ⊢[PRAAx] le two (ChangedLevelEulerFactorName.radius : PTm n) := by
  have h3 : Γ ⊢[PRAAx] le one (num 3 : PTm n) := Common.one_le_succ (num 2)
  have h := Common.one_le_mul (pw (num 3) (num 8)) (num 3) (pw_one_le h3 (num 8)) h3
  exact le_congr (by ipra_ring) (.eqRefl _) (Common.add_le_add (le_refl one) h)

/-- At every shared report vertex on the margin strip, the regular
quotient name approximates the actual stored, unit-capped correction. -/
theorem name_against_stored (r q Q ordinal S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hd : Γ ⊢[PRAAx] dvd q Q)
    (ho : Γ ⊢[PRAAx] lt ordinal (count q)) (hS : Γ ⊢[PRAAx] le one S)
    (hleft : Γ ⊢[PRAAx] le S (num 8*i)) (hright : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H))) (hr : Γ ⊢[PRAAx] le (num 23) r) :
    Γ ⊢[PRAAx] distanceBounded
      (ap2 ChangedLevelCorrectionName.nameF r (ChangedLevelTaylorQuotient.correctionData q Q ordinal S H i j))
      (stored r q Q ordinal S H i j) (cost Q) (unit r) := by
  let m := quo Q q
  let p := precision r q Q
  let X := namedTable p q m ordinal S H i j
  let Y := storedTable p q Q ordinal S H i j
  let R : PTm n := ChangedLevelEulerFactorName.radius
  have hpos := Common.pos_of_one_le hq
  have eQ := LeanProofs.IPRA.DiophantineNumberTheory.Coprime.eq_of_dvd' hpos hd
  have hp : Γ ⊢[PRAAx] le r p := ChangedLevelCorrectionName.clock_later r q m
  have hH := le_congr (.eqRefl _) (by ipra_ring : Γ ⊢[PRAAx] two*(S*H) ≐ two*H*S) hj
  have hsrc : Γ ⊢[PRAAx] ChangedLevelCorrectionName.source q ordinal S S :=
    .andI hq (.andI ho (.andI hS hS))
  have hx := ChangedLevelNamedTableBounds.named_table_bounds p q m Q ordinal i S j (S*H) S eQ hsrc
  have hy : Γ ⊢[PRAAx] GaussianEulerCorrection.factorBounds Q Y R := unit_factor_bounds Q _ R radius_two
  have rows : Γ ⊢[PRAAx] factorDistances Q X Y rowCost (unit p) := by
    simpa only [factorDistances,LocalEulerScheduledCorrection.slotComparison,X,Y,Syn.shift,subst_unit,
      rowCost,ChangedLevelEulerFactorName.cost,CharacterRootPhaseCutoffs.productBudget,two,one,num,PTm.subst_add,PTm.subst_mul,pw,subst_ap2,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
      LocalEulerScheduledCorrection.all_slots_compare p q m Q ordinal S H i j hpos eQ ho hS hright hH hleft
        (le_trans hr hp)
  have bridge : Γ ⊢[PRAAx] correction (q*m) X ≐ correction Q X := by
    ipra_congr (correction (var 0) (var 1) : PTm 2)
      with [eQ.eqSymm,.eqRefl X] using [GaussianEulerCorrection.subst_correction]
  have read := (ChangedLevelCorrectionName.name_at (Γ := Γ) r q m ordinal i S j (S*H) S).eqTrans bridge
  have atTable := correction_distance Q X Y R rowCost (unit p)
    (le_trans (le_succ_self one) radius_two) (unit_positive p) hx hy rows
  exact distance_radius_mono_den (unit_positive r) (GaussianExponentialReference.unit_monotone hp)
    (distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) atTable)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelStoredEulerCorrection
