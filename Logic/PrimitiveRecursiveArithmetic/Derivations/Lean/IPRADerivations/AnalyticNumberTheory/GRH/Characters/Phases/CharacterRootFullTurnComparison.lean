import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterMachinFullTurnName
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootReferenceSeparation
import IPRADerivations.Analysis.Names.FiniteOperations.Products.Bounds.GaussianBoundedConstantProductName

/-! Reduce the reference angle errors to one cross-equivalence at the full turn. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootFullTurnComparison

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootObservation (phaseInput rootSample)
open CharacterRootPhaseArithmetic (phaseRatio phaseRatio_bounded phaseInput_distance_from_full_turn)
open CharacterRootPhaseCutoffs (phasePrecisionFloor rootSample_reference_distance)
open CharacterMachinFullTurnName (fullTurnName name_at)
open GaussianBoundedConstantProductName (nameF data clock sample_at)
open GaussianRadiusExponentialName (input boundedSamples inputPrecision query)
open GaussianNameEquivalence (crossEquivalent cross_at)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianRationalDistanceOrder (distance_congr distance_two_errors)
open GaussianCoefficientNameBounds (unit unit_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def angleData (h r y : PTm n) : PTm n := data one (phaseRatio h r) y

ipra_subst angleData [phaseRatio, ComplexLogarithmRemainder.subst_scale, ComplexLogarithmRemainder.oneCode]

private theorem angle_bounded (f : PR 2) (p h r y : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le r h)
    (hf : Γ ⊢[PRAAx] input f (num 8) y) :
    Γ ⊢[PRAAx] bounded (ap2 (nameF f) p (angleData h r y)) (num 8) one :=
  bound_congr (sample_at f p one (phaseRatio h r) y).eqSymm (one_mul (num 8)) (.eqRefl _)
    (bounded_product_one (phaseRatio_bounded h r hh hr)
      (GaussianRadiusExponentialName.bounded_samples_at f (num 8) y (clock p one) hf.andE₂))

theorem angle_input (f : PR 2) (h r y : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le r h)
    (hf : Γ ⊢[PRAAx] input f (num 8) y) :
    Γ ⊢[PRAAx] input (nameF f) (num 8) (angleData h r y) := by
  refine .andI (GaussianBoundedConstantProductName.name_regular f one (phaseRatio h r) y
    (.andI hf.andE₁ (phaseRatio_bounded h r hh hr))) (.allI ?_)
  have hs : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift h) := by
    simpa only [Syn.shift, one, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using Order.shift_le hh
  have fs : Γ.map Fm.shift ⊢[PRAAx] input f (num 8) (Syn.shift y) := by
    simpa only [Fm.shift, Syn.shift, GaussianRadiusExponentialName.subst_input, LeanProofs.IPRA.PTm.subst_num] using hf.shift
  simpa only [boundedSamples, Syn.shift, subst_angleData, LeanProofs.IPRA.PTm.subst_num, one,
    ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using
    angle_bounded f (var 0) (Syn.shift h) (Syn.shift r) (Syn.shift y) hs (Order.shift_le hr) fs

/-- The two-clock full-turn equivalence bounds the actual residue
phase against the query used by the named exponential sampler. -/
theorem phase_reference_distance (f : PR 2) (p h r t x y : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le r h)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p)
    (phase : Γ ⊢[PRAAx] crossEquivalent fullTurnName f x y) :
    Γ ⊢[PRAAx] distanceBounded (phaseInput p h r)
      (query (nameF f) (num 8) t (angleData h r y)) two (unit t) := by
  let k := inputPrecision (num 8) t
  let s := clock k one
  have hp' : Γ ⊢[PRAAx] le t p := le_trans (le_add_right t (num 526)) hp
  have hs : Γ ⊢[PRAAx] le t s := by
    unfold s clock GaussianFastValueCut.exponent k inputPrecision
    exact le_trans (le_trans (le_add_right _ _) (le_add_right _ _)) (le_add_right _ _)
  have hD := unit_positive (Γ := Γ) t
  have actual := distance_two_errors _ _ (unit p) (unit s) (unit t) (unit_positive p)
    (unit_positive s) hD (pw_le_pw_exp (le_succ_self one) hp')
    (pw_le_pw_exp (le_succ_self one) hs) (cross_at fullTurnName f x y p s phase)
  have full := distance_congr (name_at p h x hh) (.eqRefl _) (.eqRefl _) (.eqRefl _) actual
  exact distance_congr (.eqRefl _) (sample_at f k one (phaseRatio h r) y).eqSymm
    (.eqRefl _) (.eqRefl _)
    (phaseInput_distance_from_full_turn p h r (ap2 f s y) two (unit t) hh hr hD full)

theorem root_reference_distance (f : PR 2) (p h r t x y : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le r h)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p)
    (hf : Γ ⊢[PRAAx] input f (num 8) y)
    (phase : Γ ⊢[PRAAx] crossEquivalent fullTurnName f x y) :
    Γ ⊢[PRAAx] distanceBounded (rootSample p h r)
      (GaussianRadiusExponentialName.sample (nameF f) (num 8) t (angleData h r y))
      (one+pw (num 3) (num 8)*two) (unit t) :=
  rootSample_reference_distance (nameF f) _ p h r t two hh hr hp
    (angle_input f h r y hh hr hf) (phase_reference_distance f p h r t x y hh hr hp phase)


/-- The original sampled root retains half of a checked reference
separation margin when the dyadic phase precision pays the error. -/
theorem root_reference_apartness (f : PR 2) (p h r t x y B : PTm n)
    (hh : Γ ⊢[PRAAx] le one h) (hr : Γ ⊢[PRAAx] le r h)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hB : Γ ⊢[PRAAx] le one B)
    (hf : Γ ⊢[PRAAx] input f (num 8) y)
    (phase : Γ ⊢[PRAAx] crossEquivalent fullTurnName f x y)
    (margin : Γ ⊢[PRAAx] GaussianRationalLowerBounds.lower
      (GaussianRationalMetric.qsub
        (GaussianRadiusExponentialName.sample (nameF f) (num 8) t (angleData h r y))
        GaussianRationalReciprocal.qone) one B)
    (budget : Γ ⊢[PRAAx] le ((two*B)*(one+pw (num 3) (num 8)*two)) (unit t)) :
    Γ ⊢[PRAAx] GaussianRationalLowerBounds.lower
      (GaussianRationalMetric.qsub (rootSample p h r) GaussianRationalReciprocal.qone) one (two*B) :=
  CharacterRootReferenceSeparation.rootSample_apartness_of_named_reference
    (nameF f) _ p h r t two B hh hr hp hB (angle_input f h r y hh hr hf)
    (phase_reference_distance f p h r t x y hh hr hp phase) margin budget


/-- Binary precision sufficient for the finite root comparison to pay
half a reference margin with denominator B. -/
def separationPrecision (B : PTm n) : PTm n :=
  GaussianRootSchedule.binaryLength ((two*B)*(one+pw (num 3) (num 8)*two))

theorem separation_precision_budget (B t : PTm n)
    (ht : Γ ⊢[PRAAx] le (separationPrecision B) t) :
    Γ ⊢[PRAAx] le ((two*B)*(one+pw (num 3) (num 8)*two)) (unit t) :=
  le_trans (GaussianRootSchedule.binary_length_correct _).andE₁
    (pw_le_pw_exp (le_succ_self one) ht)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterRootFullTurnComparison
