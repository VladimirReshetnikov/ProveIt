import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalSelectedDiskSlopes
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorLogFold
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorCenter

/-! The finite boundary logarithm on the original horizontal root table
uses a common paid radius selected from the actual factor denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSelectedDiskLogTable

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_length sequence_decode subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open LeanProofs.IPRA.Foundations.FiniteQueryDemand (finiteMaximum finiteMaximum_at)
open GaussianRationalHorner (evaluate qzero)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianBalancedRadiusSyntax (unit)
open RetainedRadiusMark (radiusMark)
open RetainedHorizontalSelectedDiskSlopes
  (slope slopeDenominator subst_slope subst_slopeDenominator computed_slope_bound slope_denominator_positive)
open CountedDiskMercatorFactor (common_radius)
open CountedDiskMercatorSum (polynomial polynomial_evaluation slopesBounded)
open CountedDiskMercatorLogFold (product_log_polynomial)
open CountedDiskMercatorCell (degree)
open CountedDiskMercatorRadialBudget (observationStage)
open CountedDiskMercatorRadialTelescope (logSample)
open CountedDiskMercatorLogCell (realTwice)

variable {n : ℕ} {Γ : List (Fm PTm n)}

@[simp] private theorem subst_radiusMark {m : ℕ} (σ : Fin n → PTm m) (J R : PTm n) (top : Bool) :
    Syn.subst σ (radiusMark J R top) = radiusMark (Syn.subst σ J) (Syn.subst σ R) top := by
  simp only [radiusMark, Search.mu, subst_ap2, subst_length, subst_pairT, ConciseIPRA.PTm.subst_succ]

def slopeBody (top : Bool) : PTm 2 :=
  let J := fstT (var 1)
  let R := sndT (var 1)
  slope J R (radiusMark J R top) (entry R (var 0)) top

def radiusBody (top : Bool) : PTm 2 :=
  let J := fstT (var 1)
  let R := sndT (var 1)
  slopeDenominator J R (radiusMark J R top) (entry R (var 0)) top

def slopes (J R : PTm n) (top : Bool) : PTm n :=
  sequence (slopeBody top) (length R) (pairT J R)

def commonDenominator (J R : PTm n) (top : Bool) : PTm n :=
  two+finiteMaximum (radiusBody top) (length R) (pairT J R)

@[simp] theorem subst_slopes {m : ℕ} (σ : Fin n → PTm m) (J R : PTm n) (top : Bool) :
    Syn.subst σ (slopes J R top) = slopes (Syn.subst σ J) (Syn.subst σ R) top := by
  simp [slopes]

@[simp] theorem subst_commonDenominator {m : ℕ} (σ : Fin n → PTm m) (J R : PTm n) (top : Bool) :
    Syn.subst σ (commonDenominator J R top) = commonDenominator (Syn.subst σ J) (Syn.subst σ R) top := by
  simp [commonDenominator,two,one]

theorem slopes_length (J R : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] length (slopes J R top) ≐ length R :=
  sequence_length _ _ _

private theorem slope_body_at (J R i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (slopeBody top) i (pairT J R) ≐ slope J R (radiusMark J R top) (entry R i) top := by
  simp only [slopeBody, inst2, subst_slope, subst_radiusMark, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (slope (var 0) (var 1) (radiusMark (var 0) (var 1) top) (entry (var 1) (var 2)) top : PTm 3)
    with [fst_pair _ _, snd_pair _ _, .eqRefl i] using [subst_radiusMark]

theorem slope_at (J R i : PTm n) (top : Bool) (hi : Γ ⊢[PRAAx] lt i (length R)) :
    Γ ⊢[PRAAx] entry (slopes J R top) i ≐ slope J R (radiusMark J R top) (entry R i) top :=
  (sequence_decode (slopeBody top) hi).eqTrans (slope_body_at J R i top)

private theorem radius_body_at (J R i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (radiusBody top) i (pairT J R) ≐
      slopeDenominator J R (radiusMark J R top) (entry R i) top := by
  simp only [radiusBody, inst2, subst_slopeDenominator, subst_radiusMark, subst_entry, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (slopeDenominator (var 0) (var 1) (radiusMark (var 0) (var 1) top) (entry (var 1) (var 2)) top : PTm 3)
    with [fst_pair _ _, snd_pair _ _, .eqRefl i] using [subst_radiusMark]

theorem common_denominator_two (J R : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] le two (commonDenominator J R top) :=
  le_add_right _ _

theorem slope_bound_at (J R i : PTm n) (top : Bool) (hi : Γ ⊢[PRAAx] lt i (length R)) :
    let D := commonDenominator J R top
    Γ ⊢[PRAAx] bounded (entry (slopes J R top) i) (pred D) D := by
  let a := radiusMark J R top
  let r := entry R i
  let E := slopeDenominator J R a r top
  let D := commonDenominator J R top
  have hE : Γ ⊢[PRAAx] le one E := slope_denominator_positive J R a r top
  have hED : Γ ⊢[PRAAx] le E D :=
    le_trans (le_congr (radius_body_at J R i top) (.eqRefl _)
      (finiteMaximum_at (radiusBody top) hi)) (le_add_left _ two)
  have strict : Γ ⊢[PRAAx] lt (pred E) E :=
    le_congr (.eqRefl _) (Common.pos_of_one_le hE).eqSymm (le_refl _)
  exact bound_congr (slope_at J R i top hi).eqSymm (.eqRefl _) (.eqRefl _)
    (common_radius _ _ _ D hE hED strict (computed_slope_bound J R i top hi))

/-- All live occurrences in the original returned table have the paid
strict logarithm radius at the same cutoff. -/
theorem slopes_bounded (J R : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] slopesBounded (slopes J R top) (length R) (commonDenominator J R top) := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift (length R)) :: Γ.map Fm.shift
  let A := Syn.shift J
  let B := Syn.shift R
  let i : PTm (n+1) := var 0
  have hi : Δ ⊢[PRAAx] lt i (length B) := by
    simpa only [Δ, i, B, Syn.shift, subst_length] using
      (Prf.hyp0 : Δ ⊢[PRAAx] lt i (Syn.shift (length R)))
  simpa only [Δ, i, A, B, Syn.shift, subst_slopes, subst_commonDenominator] using slope_bound_at A B i top hi

def logPolynomial (J R k : PTm n) (top : Bool) : PTm n :=
  polynomial (slopes J R top) (length R) (degree (commonDenominator J R top) k)

def affineProduct (J R ξ : PTm n) (top : Bool) : PTm n :=
  CountedDiskAffineLogFold.product (slopes J R top) (length R) ξ

theorem log_polynomial_length (J R k : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] length (logPolynomial J R k top) ≐ succ (degree (commonDenominator J R top) k) :=
  (polynomial_evaluation (slopes J R top) (length R) _ qzero).andE₁

/-- The affine logarithm vanishes at the center before adding the
constant of the boundary deficit. -/
theorem log_polynomial_center (J R k : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] evaluate (logPolynomial J R k top) qzero ≐ qzero :=
  (polynomial_evaluation (slopes J R top) (length R) _ qzero).andE₂.eqTrans
    (CountedDiskMercatorCenter.factor_sum_at_center (slopes J R top) (length R) _)

/-- The literal finite log polynomial reads the log of the squared
original normalized affine product on the selected unit disk. -/
theorem log_polynomial_observation (J R k ξ : PTm n) (top : Bool) (hξ : Γ ⊢[PRAAx] bounded ξ one one) :
    let p := observationStage (commonDenominator J R top) k
    Γ ⊢[PRAAx] distanceBounded (logSample p (affineProduct J R ξ top))
      (realTwice (evaluate (logPolynomial J R k top) ξ)) (num 25+num 10*length R) (unit k) :=
  product_log_polynomial _ _ _ k ξ (common_denominator_two J R top) hξ (slopes_bounded J R top)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalSelectedDiskLogTable
