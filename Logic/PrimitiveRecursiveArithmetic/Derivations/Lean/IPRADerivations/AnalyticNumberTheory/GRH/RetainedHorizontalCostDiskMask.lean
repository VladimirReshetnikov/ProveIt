import IPRADerivations.AnalyticNumberTheory.GRH.RetainedHorizontalCostSample

/-! # Strict disk masks for the original signed horizontal cost -/

set_option autoImplicit false
set_option maxRecDepth 1800
set_option maxHeartbeats 480000
set_option maxRecDepth 2000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalCostDiskMask

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bit_subst bounded_reflection formula_subst)
open GaussianRationalL1 (rawDen raw_den_positive rawGaussian)
open GaussianRationalMetric (qsub)
open ComplexLogarithmRemainder (normSq)
open RetainedHorizontalContourGeometry (centered)
open RetainedHorizontalContourFoldReading (read_centered_point)
open RetainedHorizontalContourKernelReading (horizontalPoint)
open RetainedRectangleRootSelection (physicalRoot)
open ComplexQuarticTableReading (imaginaryArgument)
open OneSidedRadiusChoice (radiusChoice)
open QuarticTaylorApproximation (anchor)
open StandardArithmetic (holds_le holds_lt eval_add eval_mul eval_zero eval_two)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (eval_numeral)
open StandardGaussianCoefficientError (read_qsub)
open StandardGaussianDistance (read_raw_norm_sq)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem eval_one (e : Fin n → ℕ) : termValue one e = 1 := rfl

/-- The exact centered form of the report's two end-disk centers. -/
def center (J : PTm n) (top : Bool) : PTm n :=
  let U := two*J+one
  centered J (num 4) two (if top then U else zero) (if top then zero else U)

noncomputable def physicalCenter (j : ℕ) (top : Bool) : ℂ :=
  ⟨2, if top then (j : ℝ)+1/2 else -((j : ℝ)+1/2)⟩

theorem read_center (J : PTm n) (top : Bool) (e : Fin n → ℕ) :
    readGaussian (center J top) e = physicalCenter (termValue J e) top - (anchor (termValue J e) : ℂ) := by
  have hTwo : 0 < termValue (two : PTm n) e := by rw [eval_two]; decide
  unfold center
  rw [read_centered_point _ _ _ _ _ e hTwo]
  congr 1
  cases top <;> apply Complex.ext <;>
    simp only [physicalCenter,horizontalPoint,imaginaryArgument,Bool.false_eq_true,if_false,if_true,
      eval_numeral,eval_zero,eval_two,eval_one,eval_add,eval_mul,Nat.cast_zero,Nat.cast_one,
      Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul,zero_sub,sub_zero] <;> ring

/-- Numerator and denominator in the unchanged `radiusChoice` schedule. -/
def radiusNumerator (R a : PTm n) : PTm n := num 615*(length R+two)+a+one
def radiusDenominator (R : PTm n) : PTm n := num 320*(length R+two)

private theorem read_radius (R a : PTm n) (e : Fin n → ℕ) :
    (termValue (radiusNumerator R a) e : ℝ)/termValue (radiusDenominator R) e =
      radiusChoice (termValue (length R) e) (termValue a e) := by
  simp only [radiusNumerator,radiusDenominator,radiusChoice,eval_numeral,eval_two,eval_one,eval_add,eval_mul]

ipra_subst radiusNumerator [PTm.subst_num,two,one]
ipra_subst radiusDenominator [PTm.subst_num,two]

@[simp] theorem subst_center {m : ℕ} (σ : Fin n → PTm m) (J : PTm n) (top : Bool) :
    Syn.subst σ (center J top) = center (Syn.subst σ J) top := by
  cases top <;> simp [center,two,one]

/-- The squared distance with its positive denominators cleared. -/
def clearedDistanceSquare (J R r : PTm n) (top : Bool) : PTm n :=
  let q := qsub (center J top) r
  let B := radiusDenominator R
  B*B*normSq (rawGaussian q)

/-- The squared radius with the same denominator as the distance. -/
def clearedRadiusSquare (J R a r : PTm n) (top : Bool) : PTm n :=
  let D := rawDen (qsub (center J top) r)
  let A := radiusNumerator R a
  A*A*(D*D)

@[simp] theorem subst_clearedDistanceSquare {m : ℕ} (σ : Fin n → PTm m) (J R r : PTm n)
    (top : Bool) :
    Syn.subst σ (clearedDistanceSquare J R r top) =
      clearedDistanceSquare (Syn.subst σ J) (Syn.subst σ R) (Syn.subst σ r) top := by
  simp only [clearedDistanceSquare, PTm.subst_mul, subst_radiusDenominator, subst_center,
    GaussianRationalL1.subst_rawGaussian, ComplexLogarithmRemainder.subst_normSq,
    GaussianRationalMetric.subst_qsub]

@[simp] theorem subst_clearedRadiusSquare {m : ℕ} (σ : Fin n → PTm m) (J R a r : PTm n)
    (top : Bool) :
    Syn.subst σ (clearedRadiusSquare J R a r top) =
      clearedRadiusSquare (Syn.subst σ J) (Syn.subst σ R) (Syn.subst σ a) (Syn.subst σ r) top := by
  simp only [clearedRadiusSquare, PTm.subst_mul, subst_radiusNumerator, subst_center,
    GaussianRationalL1.subst_rawDen, GaussianRationalMetric.subst_qsub]

private def strictTest : BFm 2 := BFm.lt (var 0) (var 1)

/-- An occurrence is selected when its squared distance is below the squared radius. -/
def diskBit (J R a r : PTm n) (top : Bool) : PTm n :=
  bit strictTest ![clearedDistanceSquare J R r top, clearedRadiusSquare J R a r top]

@[simp] theorem subst_diskBit {m : ℕ} (σ : Fin n → PTm m) (J R a r : PTm n) (top : Bool) :
    Syn.subst σ (diskBit J R a r top) =
      diskBit (Syn.subst σ J) (Syn.subst σ R) (Syn.subst σ a) (Syn.subst σ r) top := by
  simp only [diskBit, bit_subst]
  congr 1
  funext i
  fin_cases i
  · exact subst_clearedDistanceSquare σ J R r top
  · exact subst_clearedRadiusSquare σ J R a r top

theorem disk_bit_cases (J R a r : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] (diskBit J R a r top ≐ zero) ⋎ (diskBit J R a r top ≐ one) :=
  LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases strictTest _

private theorem strict_reflection (a b : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (bit strictTest ![a,b] ≐ one) (lt a b) := by
  have h := bounded_reflection (Γ := Γ) strictTest ![a,b]
  rw [← formula_subst] at h
  simpa only [strictTest,BFm.lt,BFm.le,BFm.subst,formula,PTm.subst_monus,
    PTm.subst_succ,PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,lt,le] using h

/-- The literal membership bit reflects the strict squared comparison in iPRA. -/
theorem disk_bit_lt_iff (J R a r : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] Fm.iff (diskBit J R a r top ≐ one)
      (lt (clearedDistanceSquare J R r top) (clearedRadiusSquare J R a r top)) :=
  strict_reflection _ _

private theorem strict_read (a b : PTm n) (e : Fin n → ℕ) :
    termValue (bit strictTest ![a,b]) e = 1 ↔ naturalTerms.Holds (lt a b) e := by
  have object := strict_reflection (Γ := []) a b
  have left := naturalTerms_sound object.andE₁ e (by intro f hf; cases hf)
  have right := naturalTerms_sound object.andE₂ e (by intro f hf; cases hf)
  change (termValue (bit strictTest ![a,b]) e = termValue one e) →
    naturalTerms.Holds (lt a b) e at left
  change naturalTerms.Holds (lt a b) e →
    (termValue (bit strictTest ![a,b]) e = termValue one e) at right
  rw [eval_one] at left right
  exact ⟨left,right⟩

private theorem scale_radius_square (x y d : ℝ) (hy : y ≠ 0) :
    x*x*(d*d) = (x/y)^2*(y*d)^2 := by
  field_simp [hy]

private theorem read_cleared_squares (J R a r : PTm n) (top : Bool) (e : Fin n → ℕ) :
    let q := qsub (center J top) r
    let y : ℝ := termValue (radiusDenominator R) e
    let d : ℝ := termValue (rawDen q) e
    let W := (y*d)^2
    let L := ‖physicalCenter (termValue J e) top-physicalRoot r J e‖
    let U := radiusChoice (termValue (length R) e) (termValue a e)
    0 < W ∧ 0 ≤ U ∧
      (termValue (clearedDistanceSquare J R r top) e : ℝ) = L^2*W ∧
      (termValue (clearedRadiusSquare J R a r top) e : ℝ) = U^2*W := by
  intro q y d W L U
  have hy : 0 < y := by
    apply Nat.cast_pos.mpr
    dsimp only [y,radiusDenominator]
    rw [eval_mul,eval_numeral,eval_add,eval_two]
    exact Nat.mul_pos (by decide) (by omega)
  have hd : 0 < d := Nat.cast_pos.mpr ((holds_le one (rawDen q) e).1
    (naturalTerms_sound (raw_den_positive (Γ := []) q) e (by simp)))
  have dist : readGaussian q e = physicalCenter (termValue J e) top-physicalRoot r J e := by
    change readGaussian (qsub (center J top) r) e = _
    rw [read_qsub,read_center,physicalRoot]
    abel
  have rad : (termValue (radiusNumerator R a) e : ℝ)/y = U := read_radius R a e
  refine ⟨pow_pos (mul_pos hy hd) _, ?_, ?_, ?_⟩
  · rw [← rad]
    exact div_nonneg (Nat.cast_nonneg _) hy.le
  · simp only [clearedDistanceSquare, eval_mul, Nat.cast_mul, read_raw_norm_sq]
    rw [show readGaussian (qsub (center J top) r) e =
      physicalCenter (termValue J e) top-physicalRoot r J e from dist]
    dsimp only [L,W,y,d,q]
    ring
  · simp only [clearedRadiusSquare, eval_mul, Nat.cast_mul]
    rw [← rad]
    change (termValue (radiusNumerator R a) e : ℝ)*(termValue (radiusNumerator R a) e : ℝ)*(d*d) =
      ((termValue (radiusNumerator R a) e : ℝ)/y)^2*(y*d)^2
    exact scale_radius_square _ _ _ hy.ne'

/-- The mask reads the strict partition at the actual returned occurrence. -/
theorem read_disk_bit (J R a r : PTm n) (top : Bool) (e : Fin n → ℕ) :
    termValue (diskBit J R a r top) e = 1 ↔
      ‖physicalCenter (termValue J e) top-physicalRoot r J e‖ <
        radiusChoice (termValue (length R) e) (termValue a e) := by
  have ⟨hW, hU, hL, hR⟩ := read_cleared_squares J R a r top e
  rw [diskBit, strict_read, holds_lt, ← Nat.cast_lt (α := ℝ), hL, hR, mul_lt_mul_iff_left₀ hW]
  exact sq_lt_sq₀ (norm_nonneg _) hU

private theorem equality_read (s t : PTm n) (e : Fin n → ℕ) :
    naturalTerms.Holds (s ≐ t) e ↔ termValue s e = termValue t e := Iff.rfl

/-- Equality in the same cleared comparison is exactly a boundary occurrence. -/
theorem read_disk_boundary (J R a r : PTm n) (top : Bool) (e : Fin n → ℕ) :
    naturalTerms.Holds (clearedDistanceSquare J R r top ≐ clearedRadiusSquare J R a r top) e ↔
      ‖physicalCenter (termValue J e) top-physicalRoot r J e‖ =
        radiusChoice (termValue (length R) e) (termValue a e) := by
  have ⟨hW, hU, hL, hR⟩ := read_cleared_squares J R a r top e
  rw [equality_read, ← Nat.cast_inj (R := ℝ), hL, hR, mul_left_inj' hW.ne']
  exact sq_eq_sq₀ (norm_nonneg _) hU

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalCostDiskMask
