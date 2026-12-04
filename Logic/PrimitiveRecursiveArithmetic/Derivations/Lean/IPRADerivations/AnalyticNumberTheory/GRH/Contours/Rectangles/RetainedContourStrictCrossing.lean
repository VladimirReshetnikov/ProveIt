import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedContourGuardScaling
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorRootSquare
import IPRADerivations.AnalyticNumberTheory.GoldbachEuler.CanonicalDecomposition

/-! # Cleared exact contours make every selected occurrence strict -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedContourStrictCrossing

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Probability.Variance (ad)
open GaussianRationalHorner (positive_product)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive)
open ComplexLogarithmRemainder (re im)
open RetainedHorizontalContourClearance (rootGapDenominator rootGapNumerator heightGuard height_guard_at)
open RetainedVerticalContourClearance (realGapNumerator realGuard real_guard_at)
open RetainedInteriorRootSquare (strictInterior strict_of_bit realPositive realNegative imagPositive imagNegative)
open RetainedRectangleRootSelection (crossingBit)
open QuarticTaylorCoefficientProgram (anchor)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem contradiction_of_zero_gap (D E gap : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (ineq : Γ ⊢[PRAAx] le (one*D) (E*gap))
    (z : Γ ⊢[PRAAx] gap ≐ zero) (F : Fm PTm n) : Γ ⊢[PRAAx] F := by
  have rhs := (congrMul (.eqRefl E) z).eqTrans (mul_zero E)
  have false : Γ ⊢[PRAAx] le one zero := le_trans hD (le_congr (one_mul D) rhs ineq)
  exact lt_irrefl zero F false

private theorem abs_gap_zero {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] ad a b ≐ zero :=
  AnalyticNumberTheory.CanonicalDecomposition.ad_of_eq h

/-- A right clearance at any positive mesh excludes abscissa equality. -/
theorem right_ne_of_clearance (J S E r : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hr : Γ ⊢[PRAAx] le (one*rootGapDenominator S r) (E*realGapNumerator J (two*S) S r)) :
    Γ ⊢[PRAAx] neg (realPositive J r ≐ two*rawDen r+realNegative r) := by
  let d := rawDen r
  let D := rootGapDenominator S r
  let rp := realPositive J r
  let rn := realNegative r
  have hd : Γ ⊢[PRAAx] le one D := positive_product _ _ hS (raw_den_positive r)
  apply Prf.impI
  have eq : (rp ≐ two*d+rn) :: Γ ⊢[PRAAx] rp ≐ two*d+rn := .hyp0
  have e : _ ⊢[PRAAx] d*(two*S)+S*rn ≐ d*(S*anchor J)+S*(re (rawGaussian r)).pos :=
    (by ipra_ring : _ ⊢[PRAAx] d*(two*S)+S*rn ≐ S*(two*d+rn)).eqTrans
      ((congrMul (.eqRefl S) eq.eqSymm).eqTrans (by dsimp [rp,realPositive]; ipra_ring))
  exact contradiction_of_zero_gap D E (realGapNumerator J (two*S) S r) hd.wk hr.wk (abs_gap_zero e) _

/-- The three side certificates and the crossed right boundary condition
make the weak rectangle test strict. -/
theorem strict_crossing_of_right_ne (R J S L U E i : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (live : Γ ⊢[PRAAx] lt i (length R))
    (hb : Γ ⊢[PRAAx] heightGuard R S zero U one E)
    (ht : Γ ⊢[PRAAx] heightGuard R S U zero one E)
    (hr : Γ ⊢[PRAAx] (crossingBit J S L U (entry R i) ≐ one) ⟶
      neg (realPositive J (entry R i) ≐ two*rawDen (entry R i)+realNegative (entry R i)))
    (hl : Γ ⊢[PRAAx] realGuard R J L S one E) :
    Γ ⊢[PRAAx] (crossingBit J S L U (entry R i) ≐ one) ⟶ strictInterior J S L U (entry R i) := by
  let r := entry R i
  let d := rawDen r
  let D := rootGapDenominator S r
  let rp := realPositive J r
  let rn := realNegative r
  let ip := imagPositive r
  let iq := imagNegative r
  have hd : Γ ⊢[PRAAx] le one D := positive_product _ _ hS (raw_den_positive r)
  have l := real_guard_at R J L S one E i hl live
  have b := height_guard_at R S zero U one E i hb live
  have t := height_guard_at R S U zero one E i ht live
  have l' : Γ ⊢[PRAAx] neg (L*d+S*rn ≐ S*rp) := by
    apply Prf.impI
    have eq : (L*d+S*rn ≐ S*rp) :: Γ ⊢[PRAAx] L*d+S*rn ≐ S*rp := .hyp0
    have e : _ ⊢[PRAAx] d*L+S*rn ≐ d*(S*anchor J)+S*(re (rawGaussian r)).pos :=
      (congrAdd (mul_comm d L) (.eqRefl _)).eqTrans (eq.eqTrans (by dsimp [rp,realPositive]; ipra_ring))
    exact contradiction_of_zero_gap D E (realGapNumerator J L S r) hd.wk l.wk (abs_gap_zero e) _
  have b' : Γ ⊢[PRAAx] neg (S*iq ≐ U*d+S*ip) := by
    apply Prf.impI
    have eq : (S*iq ≐ U*d+S*ip) :: Γ ⊢[PRAAx] S*iq ≐ U*d+S*ip := .hyp0
    have e : _ ⊢[PRAAx] d*zero+S*iq ≐ d*U+S*ip :=
      (by ipra_ring : _ ⊢[PRAAx] d*zero+S*iq ≐ S*iq).eqTrans
        (eq.eqTrans (congrAdd (mul_comm U d) (.eqRefl _)))
    exact contradiction_of_zero_gap D E (rootGapNumerator S zero U r) hd.wk b.wk (abs_gap_zero e) _
  have t' : Γ ⊢[PRAAx] neg (S*ip ≐ U*d+S*iq) := by
    apply Prf.impI
    have eq : (S*ip ≐ U*d+S*iq) :: Γ ⊢[PRAAx] S*ip ≐ U*d+S*iq := .hyp0
    have e : _ ⊢[PRAAx] d*U+S*iq ≐ d*zero+S*ip :=
      (congrAdd (mul_comm d U) (.eqRefl _)).eqTrans (eq.eqSymm.eqTrans (by ipra_ring))
    exact contradiction_of_zero_gap D E (rootGapNumerator S U zero r) hd.wk t.wk (abs_gap_zero e) _
  exact .impI (strict_of_bit J S L U r .hyp0 l'.wk (Prf.impE hr.wk .hyp0) b'.wk t'.wk)

theorem strict_crossing_of_guards (R J S L U E i : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (live : Γ ⊢[PRAAx] lt i (length R))
    (hb : Γ ⊢[PRAAx] heightGuard R S zero U one E)
    (ht : Γ ⊢[PRAAx] heightGuard R S U zero one E)
    (hr : Γ ⊢[PRAAx] realGuard R J (two*S) S one E)
    (hl : Γ ⊢[PRAAx] realGuard R J L S one E) :
    Γ ⊢[PRAAx] (crossingBit J S L U (entry R i) ≐ one) ⟶ strictInterior J S L U (entry R i) := by
  have gap := real_guard_at R J (two*S) S one E i hr live
  have right := right_ne_of_clearance J S E (entry R i) hS gap
  exact strict_crossing_of_right_ne R J S L U E i hS live hb ht (.impI right.wk) hl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedContourStrictCrossing
