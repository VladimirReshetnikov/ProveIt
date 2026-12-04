import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftContourClearance
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedSignedRectanglePrecision

/-! # The signed rectangle clock with the exact cleared left input -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSignedRectangleClearance

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (roots status)
open RetainedHorizontalContourClearance (heightGuard)
open RetainedVerticalContourClearance (realGuard)
open RetainedLeftContourClearance (left_factor_bounds left_denominator_guard)
open RetainedContourFoldPrecision (factorBounds)
open RetainedSignedGaussianResidual (value)
open RetainedSignedRectanglePrecision (commonClock signed_later_paid)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalMetric (distanceBounded)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A single cleared distance from the left abscissa to each returned
root supplies both object guards for the actual left quotient. -/
theorem signed_later_of_clearance (v r p t y h q ordinal J k H S L U B A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le S (num 4*L))
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hU₀ : Γ ⊢[PRAAx] le one U) (hU₁ : Γ ⊢[PRAAx] le U (S*H))
    (hclock : Γ ⊢[PRAAx] le (commonClock v y h q ordinal J k S L U B) p) (hpt : Γ ⊢[PRAAx] le p t)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hLower : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] heightGuard (roots (sndT T) q (fstT T) J k) S zero U A B)
    (hUpper : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] heightGuard (roots (sndT T) q (fstT T) J k) S U zero A B)
    (hRight : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] factorBounds (roots (sndT T) q (fstT T) J k)
        (RetainedRightContourPrecision.windowQueries J S H U) (two*U) B A)
    (hLeft : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] realGuard (roots (sndT T) q (fstT T) J k) J L S A B) :
    Γ ⊢[PRAAx] distanceBounded (value r t y h q ordinal J k H S L U)
      (value r p y h q ordinal J k H S L U) one (unit v) :=
  signed_later_paid v r p t y h q ordinal J k H S L U B A hq ho hy hh hS hL hA hB hJ hk hU₀ hU₁
    hclock hpt hs hLower hUpper hRight (left_factor_bounds _ J S L U B A hS hA hB hLeft)
    (left_denominator_guard q ordinal J k S L U A B hS hA hB hs hLeft)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSignedRectangleClearance
