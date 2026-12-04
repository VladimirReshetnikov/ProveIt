import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootPhaseCutoffs

/-! A regular exponential input name built from the original full-turn phase. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterMachinFullTurnName

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootObservation (phaseInput subst_phaseInput)
open CharacterRootPhaseArithmetic (phaseInput_at_order phaseInput_distance phaseInput_bounded)
open CharacterPiObservationCoherence (pi_sample_dyadic)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_from_later_observations)
open GaussianRationalMetric (distanceBounded)
open GaussianEuclideanDistanceName (pointCN)
open GaussianRadiusExponentialName (input boundedSamples)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Report full-turn phase, using positive order one as its canonical code. -/
def fullTurnName : PR 2 := PTm.toPR (phaseInput (var 0) one one : PTm 2)

theorem name_at (p h x : PTm n) (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] ap2 fullTurnName p x ≐ phaseInput p h h := by
  refine Prf.eqTrans ?_ (phaseInput_at_order p h hh).eqSymm
  simpa only [fullTurnName, ap2, subst_phaseInput, Syn.subst_var, Matrix.cons_val_zero,
    one, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using
      toPR_eq (Γ := Γ) (phaseInput (var 0) one one : PTm 2) ![p,x]

theorem name_later (p q x : PTm n) (h : Γ ⊢[PRAAx] le p q) :
    Γ ⊢[PRAAx] distanceBounded (ap2 fullTurnName q x) (ap2 fullTurnName p x) one (unit p) := by
  let E := unit (p+num 3)
  have hNum : Γ ⊢[PRAAx] le two (unit (num 3)) :=
    le_congr (pw_one two) (.eqRefl _)
      (pw_le_pw_exp (le_succ_self one) (le_of_eq_add (d := two) (by ipra_ring)))
  have cap : Γ ⊢[PRAAx] le ((two*one)*unit p) (one*E) :=
    le_congr (by ipra_ring) ((pw_add two p (num 3)).eqSymm.eqTrans (one_mul E).eqSymm)
      (mul_le_mul_left (unit p) hNum)
  have phase := phaseInput_distance p q one one one E (le_refl one) (le_refl one)
    (unit_positive _) (pi_sample_dyadic (p+num 3) (q+num 3) (add_le_add_right (num 3) h))
  have bound := distance_radius_mono _ _ _ _ _ _ (unit_positive (p+num 3)) (unit_positive p) cap phase
  exact distance_congr (name_at q one x (le_refl one)).eqSymm (name_at p one x (le_refl one)).eqSymm
    (.eqRefl _) (.eqRefl _) bound

theorem name_regular (x : PTm n) : Γ ⊢[PRAAx] pointCN fullTurnName x := by
  refine .allI (.allI ?_)
  exact distance_from_later_observations _ _ _ _ (name_later _ _ _ Prf.hyp0)
    (name_later _ _ _ Prf.hyp0)

theorem name_bounded (p x : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalMetric.bounded (ap2 fullTurnName p x) (num 8) one :=
  GaussianRationalReciprocal.bound_congr (name_at p one x (le_refl one)).eqSymm (.eqRefl _) (.eqRefl _)
    (phaseInput_bounded p one one (le_refl one) (le_refl one)
      (CharacterPiRadius.piSample_bounded (p+num 3)))

/-- The exact report phase is a valid input for the radius-eight
exponential name. -/
theorem full_turn_input (x : PTm n) : Γ ⊢[PRAAx] input fullTurnName (num 8) x := by
  refine .andI (name_regular x) (.allI ?_)
  simpa only [boundedSamples, Syn.shift, LeanProofs.IPRA.PTm.subst_num, one,
    ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ] using
      name_bounded (var 0) (Syn.shift x)


open CharacterRootObservation (rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor rootSample_reference_distance)
open GaussianRationalReciprocal (qone)
open GaussianRationalDistanceOrder (distance_triangle_same distance_radius_mono_den distance_symmetric)
open GaussianRadiusExponentialName (sample inputPrecision query data nameF)
open GaussianNameEquivalence (crossEquivalent cross_diagonal_at)
open GaussianGammaCanonicalExponent (constantF constant_at)

private theorem later_clocks (p q t x : PTm n) (hp : Γ ⊢[PRAAx] le t p)
    (hq : Γ ⊢[PRAAx] le t q) :
    Γ ⊢[PRAAx] distanceBounded (ap2 fullTurnName p x) (ap2 fullTurnName q x) one (unit t) := by
  have hD := unit_positive (Γ := Γ) t
  refine .orE (le_total p q) ?_ ?_
  · have bound := distance_radius_mono_den hD.wk (pw_le_pw_exp (le_succ_self one) hp.wk)
      (name_later p q x Prf.hyp0)
    exact distance_symmetric _ _ _ _ hD.wk bound
  · exact distance_radius_mono_den hD.wk (pw_le_pw_exp (le_succ_self one) hq.wk)
      (name_later q p x Prf.hyp0)

/-- The full-turn sample differs from the exponential of its actual
input name by a checked finite Taylor and input-precision budget. -/
theorem full_turn_sample_distance (p h t x : PTm n)
    (hh : Γ ⊢[PRAAx] le one h)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (rootSample p h h) (sample fullTurnName (num 8) t x)
      (one+pw (num 3) (num 8)*one) (unit t) := by
  have hp' := le_trans (le_add_right t (num 526)) hp
  have hq : Γ ⊢[PRAAx] le t (inputPrecision (num 8) t) := by
    unfold inputPrecision
    exact le_trans (le_add_right _ _) (le_add_right _ _)
  exact rootSample_reference_distance fullTurnName x p h h t one hh (le_refl _) hp (full_turn_input x)
    (distance_congr (name_at p h x hh) (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (later_clocks p (inputPrecision (num 8) t) t x hp' hq))

/-- A period identity for the exponential name pays the actual full-turn
premise of wrapped multiplication at a finite dyadic precision. -/
theorem full_turn_sample_of_exp_cross (p h t x : PTm n)
    (hh : Γ ⊢[PRAAx] le one h)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p)
    (period : Γ ⊢[PRAAx] crossEquivalent (nameF fullTurnName) constantF (data (num 8) x) qone) :
    Γ ⊢[PRAAx] distanceBounded (rootSample p h h) qone
      (num 3+pw (num 3) (num 8)) (unit t) := by
  have turn := distance_congr (.eqRefl _) (constant_at t qone) (.eqRefl _) (.eqRefl _)
    (cross_diagonal_at t period)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ (sample fullTurnName (num 8) t x) _ _ _ (unit t)
      (unit_positive t) (full_turn_sample_distance p h t x hh hp) turn)


/-- It suffices to identify the Machin input name with a radius-eight
phase whose exponential is already known to be periodic. -/
theorem full_turn_sample_of_phase_cross (f : PR 2) (p h t x y : PTm n)
    (hh : Γ ⊢[PRAAx] le one h)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p)
    (hf : Γ ⊢[PRAAx] input f (num 8) y)
    (phase : Γ ⊢[PRAAx] crossEquivalent fullTurnName f x y)
    (period : Γ ⊢[PRAAx] crossEquivalent (nameF f) constantF (data (num 8) y) qone) :
    Γ ⊢[PRAAx] distanceBounded (rootSample p h h) qone
      (num 3+pw (num 3) (num 8)) (unit t) :=
  full_turn_sample_of_exp_cross p h t x hh hp
    (GaussianNameEquivalence.cross_trans _ _ _ _ _ _
      (GaussianRadiusExponentialName.cross_proper _ _ _ _ _ (full_turn_input x) hf phase) period)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CharacterMachinFullTurnName
