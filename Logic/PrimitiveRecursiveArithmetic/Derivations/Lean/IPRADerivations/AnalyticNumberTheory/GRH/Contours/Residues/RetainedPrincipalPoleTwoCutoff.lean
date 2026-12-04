import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedPrincipalPoleCenter

/-! Cancellation of the actual appended principal pole in the original two-cutoff comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalPoleTwoCutoff

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (qadd positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open RetainedRectangleRootSelection (crossingBit)
open RetainedRectangleResidueSampling (residueRow)
open RetainedContourAppendPoint (appendPoint)
open PrincipalPoleContourGuards (pole)
open RetainedRightContourKernelError (phaseBudget)
open RetainedPrincipalPoleCenter (center center_at_double appended_pole_against_center)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def poleEntry (J R : PTm n) : PTm n := entry (appendPoint R (pole J)) (length R)

/-- The two actual selected pole samples cancel to precisely their numerical
sampling allowances. Each rectangle retains its own marks and sample clock. -/
theorem doubled_cutoff_pole_distance (p₁ y h J₁ S₁ X₁ U₁ R₁ p₂ J₂ S₂ X₂ U₂ R₂ : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hit₁ : Γ ⊢[PRAAx] crossingBit J₁ S₁ X₁ U₁ (poleEntry J₁ R₁) ≐ one)
    (hit₂ : Γ ⊢[PRAAx] crossingBit J₂ S₂ X₂ U₂ (poleEntry J₂ R₂) ≐ one) :
    let s₁ := residueRow p₁ y h J₁ S₁ X₁ U₁ (poleEntry J₁ R₁)
    let s₂ := residueRow p₂ (two*y) (two*h) J₂ S₂ X₂ U₂ (poleEntry J₂ R₂)
    let e₁ := phaseBudget y h
    let e₂ := phaseBudget (two*y) (two*h)
    let d₁ := (two*h)*unit p₁
    let d₂ := (two*(two*h))*unit p₂
    Γ ⊢[PRAAx] distanceBounded s₂ (qadd s₁ s₁) (e₂*d₁+two*e₁*d₂) (d₂*d₁) := by
  intro s₁ s₂ e₁ e₂ d₁ d₂
  have htwo : Γ ⊢[PRAAx] le one two := Common.one_le_succ one
  have hH := positive_product (Γ := Γ) two h htwo hh
  have hd₁ : Γ ⊢[PRAAx] le one d₁ := positive_product _ _ hH (unit_positive p₁)
  have hd₂ : Γ ⊢[PRAAx] le one d₂ := positive_product _ _ (positive_product _ _ htwo hH) (unit_positive p₂)
  have v₁ : Γ ⊢[PRAAx] distanceBounded s₁ (center y h) e₁ d₁ :=
    appended_pole_against_center p₁ y h J₁ S₁ X₁ U₁ R₁ hy hh hit₁
  have v₂ : Γ ⊢[PRAAx] distanceBounded s₂ (center (two*y) (two*h)) e₂ d₂ :=
    appended_pole_against_center p₂ (two*y) (two*h) J₂ S₂ X₂ U₂ R₂
      (positive_product _ _ htwo hy) hH hit₂
  let c := center y h
  let c₂ := center (two*y) (two*h)
  have both : Γ ⊢[PRAAx] distanceBounded (qadd s₁ s₁) (qadd c c) (e₁+e₁) d₁ :=
    GaussianNameArithmetic.sum_distance s₁ c s₁ c e₁ e₁ d₁ hd₁ v₁ v₁
  have pair : Γ ⊢[PRAAx] distanceBounded c₂ (qadd s₁ s₁) (e₁+e₁) d₁ :=
    distance_congr (center_at_double y h).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (distance_symmetric (qadd s₁ s₁) (qadd c c) (e₁+e₁) d₁ hd₁ both)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (GaussianReconstructionRoots.distance_triangle s₂ c₂ (qadd s₁ s₁) e₂ d₂ (e₁+e₁) d₁ hd₂ hd₁ v₂ pair)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPrincipalPoleTwoCutoff
