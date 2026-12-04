import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourKernelError
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticContinuedReading
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.OneSidedRightEdgeError

/-! # Accuracy of the literal right-contour weight in the standard model -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourKernelReading

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (termValue naturalTerms naturalTerms_sound)
open StandardGaussian (readGaussian readGaussian_represented_model readInteger readInteger_nat read_ofGaussian read_code)
open StandardGaussianFiniteFolds (read_eq_of_value_eq eval_numeral)
open StandardArithmetic (holds_le eval_add eval_mul eval_two eval_pw eval_zero)
open ComplexPhaseReading (read_qadd read_qmul read_qone)
open StandardGaussianCoefficientError (read_qsub)
open ComplexQuarticTableReading (observedPhase exactPhase imaginaryArgument readPhase_terms observedPhase_error)
open RetainedRightContourRootSum (rightPoint contourStep kernelDenominator kernel rowWeight
  physical_query kernel_denominator_inverse)
open QuadraticRightBoxGrid (centeredVertex)
open OneSidedPerronInversion (eulerPoint eulerPoint_re)
open OneSidedHorizontalError (smoothingKernel)
open GaussianRationalHorner (ofGaussian)
open GaussianRationalNaturalScale (naturalPoint)
open scoped Fm

variable {n : ℕ}

/-- Read the code at a valuation whose actual denominator is positive. -/
private theorem read_positive_code (x y : ZT n) (D : PTm n) (e : Fin n → ℕ)
    (hD : 0 < termValue D e) :
    readGaussian (ofGaussian (ComplexLogarithmRemainder.code x y) D) e =
      ⟨readInteger x e / (termValue D e : ℝ), readInteger y e / (termValue D e : ℝ)⟩ := by
  have hp : ∀ φ ∈ [le one D], naturalTerms.Holds φ e := by
    intro φ h
    have eq : φ = le one D := by simpa using h
    rw [eq]
    exact (holds_le one D e).2 hD
  have h := naturalTerms_sound (GaussianRationalHorner.ofGaussian_represents
    (ComplexLogarithmRemainder.code x y) D
      (Prf.hyp0 : [le one D] ⊢[PRAAx] le one D)) e hp
  rw [readGaussian_represented_model _ _ _ e h hD,(read_code x y e).1,(read_code x y e).2]

private theorem read_natural (a : PTm n) (e : Fin n → ℕ) :
    readGaussian (naturalPoint a) e = (termValue a e : ℂ) := by
  let c : PTm n := ComplexLogarithmRemainder.oneCode
  let z := ComplexLogarithmRemainder.scale a c
  have h := StandardGaussian.readGaussian_represented (naturalPoint a) z one e
    (GaussianRationalNaturalScale.natural_point_represents a) (show 0 < termValue (one : PTm n) e from Nat.one_pos)
  have hz := ComplexQuarticTableReading.read_integer_scale a c e
  have hone : StandardGaussianDistance.readGaussianInteger c e = 1 := by
    dsimp only [c]
    rw [ComplexLogarithmRemainder.oneCode,StandardGaussianDistance.readGaussianInteger,
      (read_code (ZT.ofNat one) (ZT.ofNat zero) e).1,(read_code (ZT.ofNat one) (ZT.ofNat zero) e).2,
      readInteger_nat,readInteger_nat,eval_zero]
    apply Complex.ext <;> simp [show termValue (one : PTm n) e = 1 from rfl]
  rw [hone,mul_one] at hz
  exact h.trans (by simpa only [show termValue (one : PTm n) e = 1 from rfl,Nat.cast_one,div_one,
    StandardGaussianDistance.readGaussianInteger] using hz)

/-- Read an actual natural scaling as scalar multiplication. -/
theorem read_natScale (a q : PTm n) (e : Fin n → ℕ) :
    readGaussian (GaussianRationalNaturalScale.natScale a q) e = (termValue a e : ℂ)*readGaussian q e := by
  rw [StandardGaussian.readGaussian_congr e (GaussianRationalNaturalScale.natScale_as_product _ _),
    read_qmul,read_natural]

/-- The ordinate of the row indexed by `j` in the rational mesh. -/
noncomputable def ordinate (S H j : ℕ) : ℝ := (j : ℝ)/S-H

theorem read_right_point (S H j : PTm n) (e : Fin n → ℕ) (hS : 0 < termValue S e) :
    readGaussian (rightPoint S H j) e = eulerPoint (ordinate (termValue S e) (termValue H e) (termValue j e)) := by
  change readGaussian (ofGaussian (ComplexLogarithmRemainder.code (ZT.ofNat (two*S))
      (⟨j,S*H⟩ : ZT n)) S) e = _
  rw [read_positive_code _ _ _ _ hS,readInteger_nat,eval_mul,eval_two]
  have hs : (termValue S e : ℝ) ≠ 0 := by positivity
  apply Complex.ext <;> simp [eulerPoint,ordinate,StandardGaussian.readInteger,eval_mul,hs,sub_div]

private theorem read_contour_step (S : PTm n) (e : Fin n → ℕ) (hS : 0 < termValue S e) :
    readGaussian (contourStep S) e = Complex.I/(termValue S e : ℂ) := by
  rw [contourStep,ComplexPhase.numerator,read_positive_code _ _ _ _ hS,readInteger_nat,eval_zero]
  apply Complex.ext <;> simp [StandardGaussian.readInteger]

private theorem read_object_eq {Γ : List (Fm PTm n)} (u v : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e)
    (hd : Γ ⊢[PRAAx] u ≐ v) : readGaussian u e = readGaussian v e :=
  read_eq_of_value_eq e (@naturalTerms_sound n Γ (u ≐ v) hd e valid)

/-- Read the original centered query using its checked translation to the
physical right-side point. -/
theorem read_centered_right_point (J S H j : PTm n) (e : Fin n → ℕ)
    (hS : 0 < termValue S e) :
    readGaussian (centeredVertex J S H (two*S) j) e =
      eulerPoint (ordinate (termValue S e) (termValue H e) (termValue j e)) -
        (QuarticTaylorApproximation.anchor (termValue J e) : ℂ) := by
  have valid : naturalTerms.Holds (le one S) e := (holds_le _ _ e).2 hS
  have eq := read_eq_of_value_eq e (StandardArithmetic.eval_eq_single e valid
    (physical_query J S H j Prf.hyp0))
  rw [read_qadd,read_natural,QuarticTaylorCoefficientReading.eval_anchor,
    read_right_point _ _ _ _ hS] at eq
  exact eq_sub_iff_add_eq.2 eq

private theorem read_object_inverse {Γ : List (Fm PTm n)} (a b : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e)
    (hd : Γ ⊢[PRAAx] GaussianRationalHorner.qmul a b ≐ GaussianRationalSyntheticDivision.qone) :
    readGaussian b e = (readGaussian a e)⁻¹ := by
  have hprod : readGaussian a e*readGaussian b e = 1 := by
    calc
      _ = readGaussian (GaussianRationalHorner.qmul a b) e := (read_qmul a b e).symm
      _ = readGaussian GaussianRationalSyntheticDivision.qone e :=
        read_object_eq (GaussianRationalHorner.qmul a b) GaussianRationalSyntheticDivision.qone e valid hd
      _ = _ := read_qone e
  have nz : readGaussian a e ≠ 0 := by
    intro hz
    simp [hz] at hprod
  rw [← one_div]
  exact (eq_div_iff nz).2 ((_root_.mul_comm _ _).trans hprod)

private theorem read_inverse (h S H j : PTm n) (e : Fin n → ℕ)
    (hh : 0 < termValue h e) (hS : 0 < termValue S e) :
    readGaussian (GaussianRationalReciprocal.reciprocal (kernelDenominator h S H j)) e =
      (readGaussian (kernelDenominator h S H j) e)⁻¹ := by
  let Δ := [le one h,le one S]
  have hs : ∀ φ ∈ Δ, naturalTerms.Holds φ e := by
    intro φ ha
    simp only [Δ,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact (holds_le one h e).2 hh
    · exact (holds_le one S e).2 hS
  exact read_object_inverse _ _ e hs
    (kernel_denominator_inverse h S H j
      (Prf.hyp0 : Δ ⊢[PRAAx] le one h) (Prf.hyp0.wk : Δ ⊢[PRAAx] le one S))

private noncomputable def sampledPower (p N S H j : ℕ) : ℂ :=
  (N : ℂ)^3*observedPhase p N (S*H) j S

private theorem read_kernel (p y h S H j : PTm n) (e : Fin n → ℕ)
    (hh : 0 < termValue h e) (hS : 0 < termValue S e) :
    let z := eulerPoint (ordinate (termValue S e) (termValue H e) (termValue j e))
    let sample := fun N => sampledPower (termValue p e) N (termValue S e) (termValue H e) (termValue j e)
    readGaussian (kernel p y h S H j) e =
      (sample (termValue y e+termValue h e)-sample (termValue y e))/((termValue h e : ℂ)*z*(z+1)) := by
  rw [kernel,read_qmul,read_qsub,read_natScale,read_natScale,readPhase_terms,readPhase_terms,
    read_inverse _ _ _ _ e hh hS]
  simp only [sampledPower,kernelDenominator,read_qmul,read_qadd,read_natural,read_right_point _ _ _ _ hS,
    eval_add,eval_mul,eval_pw,eval_numeral,Nat.cast_pow,div_eq_mul_inv,
    show termValue (one : PTm n) e = 1 from rfl,Nat.cast_one]

private theorem power_error (p N S H j : ℕ) (hN : 0 < N) (hS : 0 < S) :
    let z := eulerPoint (ordinate S H j)
    ‖(N : ℂ)^(z+1) - sampledPower p N S H j‖ ≤ (N : ℝ)^3/(2 : ℝ)^p := by
  let z := eulerPoint (ordinate S H j)
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  have hnr : 0 ≤ (N : ℝ) := by positivity
  have hpow : (N : ℂ)^(z+1) = (N : ℂ)^3*exactPhase N (S*H) j S := by
    have e : z+1 = (3 : ℂ)+(ordinate S H j : ℂ)*Complex.I := by
      unfold z eulerPoint
      ring
    rw [e,Complex.cpow_add _ _ hn,show (3 : ℂ) = ((3 : ℕ) : ℂ) from rfl,Complex.cpow_natCast,
      Complex.cpow_def_of_ne_zero hn,exactPhase]
    have hcast : (N : ℂ) = ((N : ℝ) : ℂ) := by exact_mod_cast (rfl : (N : ℝ) = N)
    rw [hcast,← Complex.ofReal_log hnr]
    congr 2
    simp only [imaginaryArgument,ordinate,Nat.cast_mul,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_mul]
    push_cast
    have hs : (S : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hS
    field_simp
    ring
  have bound := observedPhase_error (N := N) (n := N) (tpos := S*H) (tneg := j) (den := S) p hN
    le_rfl (ComplexQuarticTableReading.phaseLimits_compiled _ _ _ _ hS)
  change ‖(N : ℂ)^(z+1) - sampledPower p N S H j‖ ≤ _
  rw [hpow,sampledPower,← mul_sub,norm_mul,norm_pow,Complex.norm_natCast]
  calc
    _ ≤ (N : ℝ)^3*(1/(2 : ℝ)^p) := mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by ring

/-- Standard-model error of the actual oriented weight against the
original Perron smoothing kernel at the same mesh vertex. -/
theorem row_weight_error (p y h S H j : PTm n) (e : Fin n → ℕ)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e) (hS : 0 < termValue S e) :
    let z := eulerPoint (ordinate (termValue S e) (termValue H e) (termValue j e))
    let Y := termValue y e+termValue h e
    ‖(Complex.I/(termValue S e : ℂ))*smoothingKernel (termValue y e) Y (termValue h e) z -
        readGaussian (rowWeight p y h S H j) e‖ ≤
      (((Y : ℝ)^3+(termValue y e : ℝ)^3)/
        (6*(termValue h e : ℝ)*(termValue S e : ℝ)*(2 : ℝ)^(termValue p e))) := by
  let s := termValue S e
  let x := termValue y e
  let h' := termValue h e
  let Y := x+h'
  let z := eulerPoint (ordinate s (termValue H e) (termValue j e))
  let exp := fun N => sampledPower (termValue p e) N s (termValue H e) (termValue j e)
  let d := (h' : ℂ)*z*(z+1)
  have hd : 6*(h' : ℝ) ≤ ‖d‖ := by
    have lo : (2 : ℝ) ≤ ‖z‖ := by simpa [z, eulerPoint_re] using Complex.abs_re_le_norm z
    have hi : (3 : ℝ) ≤ ‖z+1‖ := by
      have e' := Complex.abs_re_le_norm (z+1)
      simp only [z,Complex.add_re,Complex.one_re,eulerPoint_re] at e'
      norm_num at e'
      exact e'
    change 6*(h' : ℝ) ≤ ‖(h' : ℂ)*z*(z+1)‖
    rw [norm_mul,norm_mul,Complex.norm_natCast]
    nlinarith [mul_le_mul lo hi (by norm_num : (0 : ℝ) ≤ 3) (norm_nonneg z),
      mul_le_mul_of_nonneg_left (mul_le_mul lo hi (by norm_num : (0 : ℝ) ≤ 3) (norm_nonneg z))
        (Nat.cast_nonneg h')]
  have hY : 0 < Y := Nat.add_pos_left hy _
  have H₁ := power_error (termValue p e) Y s (termValue H e) (termValue j e) hY hS
  have H₀ := power_error (termValue p e) x s (termValue H e) (termValue j e) hy hS
  have Num : ‖((Y : ℂ)^(z+1)-(x : ℂ)^(z+1))-(exp Y-exp x)‖ ≤
      ((Y : ℝ)^3+(x : ℝ)^3)/(2 : ℝ)^(termValue p e) := by
    calc
      _ = ‖((Y : ℂ)^(z+1)-exp Y)-((x : ℂ)^(z+1)-exp x)‖ := by congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (by rw [add_div]; exact add_le_add H₁ H₀)
  change ‖(Complex.I/(s : ℂ))*smoothingKernel (x : ℝ) (Y : ℝ) (h' : ℝ) z -
      readGaussian (rowWeight p y h S H j) e‖ ≤ _
  rw [rowWeight,read_qmul,read_contour_step _ _ hS,read_kernel _ _ _ _ _ _ e hh hS,smoothingKernel]
  change ‖(Complex.I/(s : ℂ))*(((Y : ℂ)^(z+1)-(x : ℂ)^(z+1))/d)-
      (Complex.I/(s : ℂ))*((exp Y-exp x)/d)‖ ≤ _
  rw [← mul_sub,← sub_div,norm_mul,norm_div,norm_div,Complex.norm_I,Complex.norm_natCast]
  have hdn : 0 < 6*(h' : ℝ) := by positivity
  have hds : 0 ≤ 1/(s : ℝ) := by positivity
  have hn : 0 ≤ ((Y : ℝ)^3+(x : ℝ)^3)/(2 : ℝ)^(termValue p e) := by positivity
  calc
    _ ≤ (1/(s : ℝ))*((((Y : ℝ)^3+(x : ℝ)^3)/(2 : ℝ)^(termValue p e))/(6*(h' : ℝ))) :=
      mul_le_mul_of_nonneg_left
        ((div_le_div_of_nonneg_right Num (norm_nonneg d)).trans (div_le_div_of_nonneg_left hn hdn hd)) hds
    _ = _ := by ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourKernelReading
