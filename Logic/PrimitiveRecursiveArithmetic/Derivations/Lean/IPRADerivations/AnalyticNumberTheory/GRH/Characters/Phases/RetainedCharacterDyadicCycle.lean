import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootSeparation

/-! A modulus-wide clock for the actual sampled retained character cycle. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterDyadicCycle

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GeneratedExponentTables (block count block_entry)
open RawExponentTableProgram (totientT)
open NonprincipalTaylorCoefficientProgram (valuePrecision)
open CharacterCyclicRootMultiplication (cyclicProductBudget cycle_bound_of_separation)
open RetainedCharacterCycle (selectedExponent selectedExponent_range selectedRoot cycleSum)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootSeparation (separationPrecision separationDenominator separation_denominator_positive root_sample_lower)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalLowerBounds (lower_congr)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianRationalReciprocal (qone)
open GaussianCoefficientNameBounds (unit_positive bounded_radius_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def cycleNumerator (q : PTm n) : PTm n :=
  q*cyclicProductBudget*separationDenominator (totientT q)

/-- Common clock that pays separation and the requested dyadic cycle error. -/
def cyclePrecision (q u : PTm n) : PTm n :=
  separationPrecision (totientT q)+GaussianRootSchedule.binaryLength (cycleNumerator q)+u

ipra_subst cycleNumerator [cyclicProductBudget, CharacterRootWrappedProduct.wrapBudget,
  CharacterRootPhaseCutoffs.productBudget, separationDenominator, CharacterRootQuarterSeparation.halfTurnDenominator,
  CharacterRootQuarterFactors.separationFactor, RawExponentTableProgram.subst_totientT, pw, subst_ap2,
  two, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

ipra_subst cyclePrecision [separationPrecision, GaussianRootSchedule.subst_binaryLength,
  CharacterRootQuarterProduct.fourthPowerBudget, CharacterRootComplement.complementProductBudget,
  CharacterRootPhaseCutoffs.productBudget, CharacterRootQuarterSeparation.halfTurnDenominator,
  CharacterRootQuarterFactors.separationFactor, RawExponentTableProgram.subst_totientT, pw, subst_ap2,
  two, one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem cycle_budget (q u : PTm n) :
    Γ ⊢[PRAAx] le (cycleNumerator q*pw two u) (one*pw two (cyclePrecision q u)) := by
  let l := GaussianRootSchedule.binaryLength (cycleNumerator q)
  have h := (GaussianRootSchedule.binary_length_correct (Γ := Γ) (cycleNumerator q)).andE₁
  have hp : Γ ⊢[PRAAx] le (l+u) (cyclePrecision q u) := by
    unfold cyclePrecision
    exact le_congr (.eqRefl _) (by dsimp only [l]; ipra_ring)
      (le_add_left (l+u) (separationPrecision (totientT q)))
  exact le_trans
    (le_congr (.eqRefl _) (pw_add two l u).eqSymm (mul_le_mul_right (pw two u) h))
    (le_congr (.eqRefl _) (one_mul _).eqSymm (pw_le_pw_exp (le_succ_self one) hp))

theorem cycle_precision_le_sample (q J s j u : PTm n)
    (hs : Γ ⊢[PRAAx] le (phasePrecisionFloor (cyclePrecision q u)) s) :
    Γ ⊢[PRAAx] le (phasePrecisionFloor (cyclePrecision q u)) (valuePrecision q J s j) := by
  unfold valuePrecision
  exact le_trans hs (le_trans (le_add_right _ _) (le_add_right _ _))

/-- The original period fold is within one dyadic unit of zero, at any
literal root sampling precision above the computed floor. -/
theorem cycle_dyadic (q a p u : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] lt a (count q))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (cyclePrecision q u)) p) :
    let T := entry (block q) a
    Γ ⊢[PRAAx] bounded (cycleSum (sndT T) q (fstT T) p) one (pw two u) := by
  let T := entry (block q) a
  let h := fstT T
  let m := totientT q
  let r := selectedExponent q a
  let B := separationDenominator m
  let t := cyclePrecision q u
  have ho : Γ ⊢[PRAAx] h ≐ m :=
    (congrFst (block_entry q a ha)).eqTrans (fst_pair _ _)
  have selected := selectedExponent_range q a hq ha
  have hr : Γ ⊢[PRAAx] lt r m := lt_congr (.eqRefl _) ho selected.andE₂
  have hm : Γ ⊢[PRAAx] le one m := le_trans selected.andE₁ (le_of_lt hr)
  have ht : Γ ⊢[PRAAx] le (separationPrecision m) t :=
    le_trans (le_add_right _ _) (le_add_right _ _)
  have hrcol : Γ ⊢[PRAAx] rootSample p m r ≐ selectedRoot q a p := by
    change Γ ⊢[PRAAx] rootSample p m r ≐ rootSample p h r
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with
      [.eqRefl p,ho.eqSymm,.eqRefl r] using [subst_rootSample]
  have apart := lower_congr (qsub_congr hrcol (.eqRefl qone)) (.eqRefl _) (.eqRefl _)
    (root_sample_lower p m r t hm selected.andE₁ hr ht hp)
  exact bounded_radius_mono _ _ _ _ _ (unit_positive t) (unit_positive u) (cycle_budget q u)
    (cycle_bound_of_separation q a p t B hq ha
      (separation_denominator_positive m hm) hp apart)

/-- The original period fold is within one dyadic unit of zero, at any
literal coefficient sampling precision above the computed floor. -/
theorem scheduled_cycle_dyadic (q a J s j u : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] lt a (count q))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (cyclePrecision q u)) (valuePrecision q J s j)) :
    let T := entry (block q) a
    Γ ⊢[PRAAx] bounded (cycleSum (sndT T) q (fstT T) (valuePrecision q J s j)) one (pw two u) :=
  cycle_dyadic q a (valuePrecision q J s j) u hq ha hp

/-- A literal root sampling clock independent of the weight and phase clocks. -/
def cycleSamplePrecision (q u : PTm n) : PTm n := phasePrecisionFloor (cyclePrecision q u)

ipra_subst cycleSamplePrecision [CharacterRootPhaseCutoffs.subst_phasePrecisionFloor]

theorem cycle_dyadic_at_sample (q a u : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] lt a (count q)) :
    let T := entry (block q) a
    Γ ⊢[PRAAx] bounded (cycleSum (sndT T) q (fstT T) (cycleSamplePrecision q u)) one (pw two u) :=
  cycle_dyadic q a (cycleSamplePrecision q u) u hq ha (le_refl _)

/-- A sufficient input precision can be chosen before the coefficient
degree and the retained packet index are read. -/
theorem scheduled_cycle_dyadic_of_input_precision (q a J s j u : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (ha : Γ ⊢[PRAAx] lt a (count q))
    (hs : Γ ⊢[PRAAx] le (phasePrecisionFloor (cyclePrecision q u)) s) :
    let T := entry (block q) a
    Γ ⊢[PRAAx] bounded (cycleSum (sndT T) q (fstT T) (valuePrecision q J s j)) one (pw two u) :=
  scheduled_cycle_dyadic q a J s j u hq ha (cycle_precision_le_sample q J s j u hs)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterDyadicCycle
