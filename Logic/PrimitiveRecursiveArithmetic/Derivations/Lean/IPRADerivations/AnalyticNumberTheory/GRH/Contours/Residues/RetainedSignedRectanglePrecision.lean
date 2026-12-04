import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourPrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourPrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftContourPrecision
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedSignedGaussianResidual

/-! # One object precision for the exact five signed rectangle folds -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSignedRectanglePrecision

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (roots status)
open RetainedHorizontalContourClearance (heightGuard)
open RetainedHorizontalContourFold (denominatorGuard)
open RetainedTaylorRightEdgeSplitMargin (buffer)
open RetainedContourFoldPrecision (factorBounds)
open RetainedSelectedRectangleVerifier (samplingPrecision sampling_precision_power)
open RetainedSignedGaussianResidual (residues value value_distance_of_folds)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_radius_mono)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def residueNumerator (y h q ordinal J k : PTm n) : PTm n :=
  let T := entry (block q) ordinal
  length (roots (sndT T) q (fstT T) J k)*RetainedRealKernelPrecision.precisionNumerator y h

def precisionNumerator (y h q ordinal J k S L U B : PTm n) : PTm n :=
  RetainedHorizontalContourPrecision.precisionNumerator y h q ordinal J k S L B+
  RetainedRightContourPrecision.precisionNumerator y h q ordinal J k U B+
  RetainedLeftContourPrecision.precisionNumerator y h q ordinal J k U B+
  residueNumerator y h q ordinal J k

/-- The common phase clock reserves four bits for adding four edge
bounds and charging the residue bound eight times. -/
def commonClock (v y h q ordinal J k S L U B : PTm n) : PTm n :=
  samplingPrecision (v+num 4) (precisionNumerator y h q ordinal J k S L U B)

private theorem smaller_clock (v x y : PTm n) (h : Γ ⊢[PRAAx] le x y) :
    Γ ⊢[PRAAx] le (samplingPrecision v x) (samplingPrecision v y) := by
  apply add_le_add_left v
  refine .orE (lt_or_le (binaryLength y) (binaryLength x)) ?_ Prf.hyp0
  exact .botE _ (.impE (binary_length_minimal x (binaryLength y) Prf.hyp0)
    (le_trans h.wk (binary_length_correct y).andE₁))

/-- On the fixed rectangle, changing the common phase precision moves
the exact signed residual by at most one unit at the requested dyadic
precision. The retained split, Machin sample, geometry, and crossing
mask are identical. -/
theorem signed_later_paid (v r p t y h q ordinal J k H S L U B A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le S (num 4*L))
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hU₀ : Γ ⊢[PRAAx] le one U) (hU₁ : Γ ⊢[PRAAx] le U (S*H))
    (hclock : Γ ⊢[PRAAx] le (commonClock v y h q ordinal J k S L U B) p)
    (hpt : Γ ⊢[PRAAx] le p t)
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
      Γ ⊢[PRAAx] factorBounds (roots (sndT T) q (fstT T) J k)
        (RetainedLeftContourFold.queryRows J S L U) (two*U) B A)
    (hLeftDen : Γ ⊢[PRAAx] denominatorGuard (buffer q ordinal J k)
      (RetainedLeftContourFold.queryRows J S L U) (two*U)) :
    Γ ⊢[PRAAx] distanceBounded (value r t y h q ordinal J k H S L U)
      (value r p y h q ordinal J k H S L U) one (unit v) := by
  let w := v+num 4
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let B₀ := RetainedHorizontalContourPrecision.precisionNumerator y h q ordinal J k S L B
  let B₁ := RetainedRightContourPrecision.precisionNumerator y h q ordinal J k U B
  let B₂ := RetainedLeftContourPrecision.precisionNumerator y h q ordinal J k U B
  let B₃ := residueNumerator y h q ordinal J k
  let C := precisionNumerator y h q ordinal J k S L U B
  have pay {x : PTm n} (hx : Γ ⊢[PRAAx] le x C) : Γ ⊢[PRAAx] le (samplingPrecision w x) p :=
    le_trans (smaller_clock w x C hx) hclock
  have e₀ : Γ ⊢[PRAAx] le B₀ C :=
    le_trans (le_add_right B₀ B₁) (le_trans (le_add_right (B₀+B₁) B₂) (le_add_right (B₀+B₁+B₂) B₃))
  have e₁ : Γ ⊢[PRAAx] le B₁ C :=
    le_trans (le_add_left B₁ B₀) (le_trans (le_add_right (B₀+B₁) B₂) (le_add_right (B₀+B₁+B₂) B₃))
  have e₂ : Γ ⊢[PRAAx] le B₂ C := le_trans (le_add_left B₂ (B₀+B₁)) (le_add_right (B₀+B₁+B₂) B₃)
  have e₃ : Γ ⊢[PRAAx] le B₃ C := le_add_left B₃ (B₀+B₁+B₂)
  have horizontal := RetainedHorizontalContourPrecision.horizontal_pair_later_paid w p t y h q ordinal J k S L U B A
    hy hh hS hA hB hU₀ (pay e₀) hpt hs hLower hUpper
  have right := RetainedRightContourPrecision.right_later_paid_of_le w p t y h q ordinal J k S H U B A
    hq ho hy hh hS hA hJ hk hU₁ hpt (pay e₁) hs hRight
  have left := RetainedLeftContourPrecision.left_later_paid_of_le w p t y h q ordinal J k S L U B A
    hy hh hS hL hA hpt (pay e₂) hs hLeftDen hLeft
  have kres := RetainedRectangleResidueSampling.residue_fold_later p t y h J S L U R hy hh hS hL hpt
  have hresPay : Γ ⊢[PRAAx] le (B₃*unit w) (one*unit p) :=
    le_congr (.eqRefl _) (one_mul _).eqSymm
      (le_trans (sampling_precision_power w B₃) (pw_le_pw_exp Common.one_le_two (pay e₃)))
  have res : Γ ⊢[PRAAx] distanceBounded (residues t y h q ordinal J k S L U)
      (residues p y h q ordinal J k S L U) one (unit w) :=
    distance_radius_mono _ _ B₃ (unit p) one (unit w) (unit_positive p) (unit_positive w) hresPay kres
  let K : PTm n := one+one+one+one+num 8*one
  have all := value_distance_of_folds r t p y h q ordinal J k H S L U S L U one one one one one (unit w)
    (unit_positive w) horizontal.andE₁ horizontal.andE₂ right left res
  have hk₁ : Γ ⊢[PRAAx] le K (num 16) :=
    le_of_eq_add (d := num 4) (by dsimp only [K]; ipra_ring)
  have hpow : Γ ⊢[PRAAx] unit w ≐ unit v*num 16 := pw_add_numeral 2 4 v
  have reserve : Γ ⊢[PRAAx] le (K*unit v) (one*unit w) :=
    le_congr (.eqRefl _) ((mul_comm _ _).eqTrans (hpow.eqSymm.eqTrans (one_mul _).eqSymm))
      (mul_le_mul_right (unit v) hk₁)
  exact distance_radius_mono _ _ K (unit w) one (unit v) (unit_positive w) (unit_positive v) reserve all

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSignedRectanglePrecision
