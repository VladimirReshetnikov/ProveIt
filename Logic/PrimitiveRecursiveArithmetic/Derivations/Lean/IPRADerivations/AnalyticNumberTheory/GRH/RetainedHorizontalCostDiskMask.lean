import IPRADerivations.AnalyticNumberTheory.GRH.RetainedHorizontalCostSample

/-! # Strict disk masks for the original signed horizontal cost -/

set_option autoImplicit false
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

private def strictTest : BFm 2 := BFm.lt (var 0) (var 1)

/-- Compare the literal squared Euclidean distance with the squared radius.
A bit of one selects the occurrence strictly inside the signed disk. -/
def diskBit (J R a r : PTm n) (top : Bool) : PTm n :=
  let q := qsub (center J top) r
  let A := radiusNumerator R a
  let B := radiusDenominator R
  let D := rawDen q
  bit strictTest ![B*B*normSq (rawGaussian q), A*A*(D*D)]

@[simp] theorem subst_diskBit {m : ℕ} (σ : Fin n → PTm m) (J R a r : PTm n) (top : Bool) :
    Syn.subst σ (diskBit J R a r top) =
      diskBit (Syn.subst σ J) (Syn.subst σ R) (Syn.subst σ a) (Syn.subst σ r) top := by
  simp only [diskBit,bit_subst]
  congr 1
  funext i
  fin_cases i <;> change Syn.subst σ (_ * _ * _) = _ * _ * _ <;>
    simp only [PTm.subst_mul,GaussianRationalL1.subst_rawDen,GaussianRationalL1.subst_rawGaussian,
      ComplexLogarithmRemainder.subst_normSq, GaussianRationalMetric.subst_qsub,
      subst_center, subst_radiusNumerator, subst_radiusDenominator]

theorem disk_bit_cases (J R a r : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] (diskBit J R a r top ≐ zero) ⋎ (diskBit J R a r top ≐ one) :=
  LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases strictTest _

private theorem strict_reflection (a b : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (bit strictTest ![a,b] ≐ one) (lt a b) := by
  have h := bounded_reflection (Γ := Γ) strictTest ![a,b]
  rw [← formula_subst] at h
  simpa only [strictTest,BFm.lt,BFm.le,BFm.subst,formula,PTm.subst_monus,
    PTm.subst_succ,PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,lt,le] using h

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

/-- The exact finite mask reads as the original strict disk partition,
on the actual returned occurrence and the original radius index. -/
theorem read_disk_bit (J R a r : PTm n) (top : Bool) (e : Fin n → ℕ) :
    termValue (diskBit J R a r top) e = 1 ↔
      ‖physicalCenter (termValue J e) top-physicalRoot r J e‖ <
        radiusChoice (termValue (length R) e) (termValue a e) := by
  let q := qsub (center J top) r
  let A := radiusNumerator R a
  let B := radiusDenominator R
  let D := rawDen q
  let x : ℝ := termValue A e
  let y : ℝ := termValue B e
  let d : ℝ := termValue D e
  let v := ‖readGaussian q e‖
  have dy : 0 < y := by
    apply Nat.cast_pos.mpr
    dsimp only [B,radiusDenominator]
    rw [eval_mul,eval_numeral,eval_add,eval_two]
    exact Nat.mul_pos (by decide) (by omega)
  have dd : 0 < d := Nat.cast_pos.mpr ((holds_le one D e).1
    (naturalTerms_sound (raw_den_positive (Γ := []) q) e (by simp)))
  have dist : readGaussian q e = physicalCenter (termValue J e) top-physicalRoot r J e := by
    change readGaussian (qsub (center J top) r) e = _
    rw [read_qsub,read_center,physicalRoot]
    abel
  have reflection : termValue (diskBit J R a r top) e = 1 ↔
      naturalTerms.Holds (lt (B*B*normSq (rawGaussian q)) (A*A*(D*D))) e :=
    strict_read (B*B*normSq (rawGaussian q)) (A*A*(D*D)) e
  apply reflection.trans
  rw [← dist, ← read_radius R a e]
  rw [holds_lt, ← Nat.cast_lt (α := ℝ)]
  simp only [eval_mul,Nat.cast_mul,read_raw_norm_sq]
  change y*y*(d^2*v^2) < x*x*(d*d) ↔ v < x/y
  rw [show y*y*(d^2*v^2) = (v*y)^2*d^2 by ring, show x*x*(d*d) = x^2*d^2 by ring,
    mul_lt_mul_iff_left₀ (pow_pos dd _), sq_lt_sq₀ (mul_nonneg (norm_nonneg _) dy.le) (Nat.cast_nonneg _),
    lt_div_iff₀ dy]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalCostDiskMask
