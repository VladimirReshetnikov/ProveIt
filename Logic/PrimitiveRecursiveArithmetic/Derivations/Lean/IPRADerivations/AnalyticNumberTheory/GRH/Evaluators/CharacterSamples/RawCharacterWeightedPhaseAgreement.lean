import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterRealWeightAgreement

/-!
# An original raw Dirichlet row near the Taylor anchor

The original real weight and phase yield one harmonic-log exponential
at the combined complex coordinate. Factoring that exponential at the
integral anchor gives the exact rational anchor weight and the
displaced exponential used by the Taylor expansion.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterWeightedPhaseAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianGammaCanonicalExponent (constantF)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_trans cross_diagonal_at)
open GaussianRationalDistanceOrder (distance_symmetric distance_triangle_same)
open GaussianRationalHorner (ofGaussian qadd qadd_canonical)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalNaturalScale (naturalPoint)
open RawCharacterNamedAnchorExponential
  (nameF data name_regular inversePower actual_phase_cross exponential_add anchor_factorization)
open RawCharacterNamedRationalPower (weightCoordinate weightData weightSample)
open RawCharacterRealWeightAgreement (rawClock raw_weight_against_later)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ordinate (tpos tneg den : PTm n) : PTm n := ofGaussian (ComplexPhase.numerator tpos tneg) den
def coordinate (a b tpos tneg den : PTm n) : PTm n := qadd (weightCoordinate a b) (ordinate tpos tneg den)
def displacement (A a b tpos tneg den : PTm n) : PTm n := qsub (coordinate a b tpos tneg den) (naturalPoint A)

def factoredF : PR 2 := multiplyF constantF nameF
def factoredData (N A a b tpos tneg den : PTm n) : PTm n :=
  multiplyData constantF nameF (inversePower A N) (data N (displacement A a b tpos tneg den))
def factoredSample (p N A a b tpos tneg den : PTm n) : PTm n :=
  ap2 factoredF p (factoredData N A a b tpos tneg den)

def rowCost (N a b tpos tneg den : PTm n) : PTm n :=
  let x := weightData N a b
  let y := ComplexPhase.data N tpos tneg den
  num 3*GaussianNameBounds.U ComplexPhase.nameF y+(multiplyModulus nameF ComplexPhase.nameF x y+one)+two

theorem factorization (N A a b tpos tneg den : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF nameF ComplexPhase.nameF) factoredF
      (multiplyData nameF ComplexPhase.nameF (weightData N a b) (ComplexPhase.data N tpos tneg den))
      (factoredData N A a b tpos tneg den) := by
  let u := weightCoordinate a b
  let v := ordinate tpos tneg den
  let x := weightData N a b
  let y := ComplexPhase.data N tpos tneg den
  have hu := name_regular N u hN
  have hv := name_regular N v hN
  have phase := GaussianGammaAdjacentCutoff.multiply_cross nameF nameF ComplexPhase.nameF nameF
    x x y (data N v) hu hu (ComplexPhase.name_regular N tpos tneg den hN) hv (cross_refl _ _ hu)
    (GaussianNameEquivalence.cross_symm _ _ _ _ (actual_phase_cross N tpos tneg den hN))
  have add := exponential_add N u v hN
  have anchor := anchor_factorization N A (coordinate a b tpos tneg den) hN (qadd_canonical u v)
  exact cross_trans _ _ _ _ _ _ phase (cross_trans _ _ _ _ _ _ add anchor)

theorem weighted_phase_against_anchor (p K N A a b tpos tneg den : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hb : Γ ⊢[PRAAx] le one b)
    (hK : Γ ⊢[PRAAx] le (rawClock p b) K) :
    Γ ⊢[PRAAx] distanceBounded (ComplexQuarticVariation.weightedPhase K p a b tpos tneg den N)
      (factoredSample p N A a b tpos tneg den) (rowCost N a b tpos tneg den) (unit p) := by
  let x := weightData N a b
  let y := ComplexPhase.data N tpos tneg den
  have hx := name_regular N (weightCoordinate a b) hN
  have hy := ComplexPhase.name_regular N tpos tneg den hN
  have rawWeight := raw_weight_against_later p p K N a b hN hb (le_refl p) hK
  have raw := GaussianNameRingLaws.product_left_error (ComplexQuarticVariation.weight K a b N)
    (weightSample p N a b) (ComplexPhase.sample p N tpos tneg den) (num 3) (unit p)
    (GaussianNameBounds.U ComplexPhase.nameF y) (GaussianNameBounds.U nameF x) (unit_positive p) rawWeight
    (GaussianNameBounds.sample_bound ComplexPhase.nameF y p hy) (GaussianNameBounds.sample_bound nameF x p hx)
  have normalized := GaussianNameRingLaws.multiply_sample_error nameF ComplexPhase.nameF x y p hx hy
  have signed := cross_diagonal_at p (factorization N A a b tpos tneg den hN)
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive p)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive p) raw
      (distance_symmetric _ _ _ _ (unit_positive p) normalized)) signed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterWeightedPhaseAgreement
