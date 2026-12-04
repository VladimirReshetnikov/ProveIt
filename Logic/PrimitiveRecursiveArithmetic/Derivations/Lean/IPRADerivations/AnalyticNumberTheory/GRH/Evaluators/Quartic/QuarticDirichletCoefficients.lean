import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorApproximation
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Finite Dirichlet coefficients at the quartic Taylor anchor

The anchor lies far inside the half-plane of absolute convergence. A
radius-one Cauchy estimate pays for the discarded Dirichlet tail there.
The coefficients are then read on the original outer disk by uniqueness.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticDirichletCoefficients

open FiniteCauchyApproximation QuarticTaylorApproximation
open QuarticCharacterReading (character)
open ComplexQuarticTableReading (character_ne_principal)
open Metric
open scoped BigOperators NNReal

/-- Ordered finite Dirichlet sum beginning at the first positive index. -/
noncomputable def finitePrefix (f : ℕ → ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ Finset.range N, LSeries.term f z (i+1)

/-- Exact coefficient of a finite head at a natural anchor. -/
noncomputable def prefixCoefficient (f : ℕ → ℂ) (a N j : ℕ) : ℂ :=
  ∑ i ∈ Finset.range N, (f (i+1) / ((i+1 : ℕ) : ℂ)^a) *
    (-(Real.log (i+1 : ℕ) : ℂ))^j / j.factorial

private theorem term_eq_exp (f : ℕ → ℂ) (i : ℕ) (z : ℂ) :
    LSeries.term f z (i+1) = f (i+1)*Complex.exp (-(Real.log (i+1 : ℕ) : ℂ)*z) := by
  let n := i+1
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  change LSeries.term f z n = f n*Complex.exp (-(Real.log n : ℂ)*z)
  rw [LSeries.term_of_ne_zero (show n ≠ 0 from Nat.succ_ne_zero i),div_eq_mul_inv,← Complex.cpow_neg,
    Complex.cpow_def_of_ne_zero hn]
  push_cast
  congr 2
  ring

private theorem term_contDiff (f : ℕ → ℂ) (i : ℕ) :
    ContDiff ℂ ⊤ (fun z => LSeries.term f z (i+1)) := by
  simp_rw [term_eq_exp]
  fun_prop

theorem prefix_contDiff (f : ℕ → ℂ) (N : ℕ) : ContDiff ℂ ⊤ (finitePrefix f N) :=
  ContDiff.sum (fun i _ => term_contDiff f i)

private theorem term_iteratedDeriv (f : ℕ → ℂ) (i j : ℕ) (z : ℂ) :
    iteratedDeriv j (fun s => LSeries.term f s (i+1)) z =
      LSeries.term f z (i+1)*(-(Real.log (i+1 : ℕ) : ℂ))^j := by
  simp_rw [term_eq_exp]
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_cexp_const_mul]
  ring

/-- The finite head has exactly the displayed coefficients at the anchor. -/
theorem prefix_iteratedDeriv_div (f : ℕ → ℂ) (a N j : ℕ) :
    iteratedDeriv j (finitePrefix f N) (a : ℂ)/j.factorial = prefixCoefficient f a N j := by
  unfold finitePrefix prefixCoefficient
  rw [iteratedDeriv_fun_sum, Finset.sum_div]
  · congr 1
    ext i
    rw [term_iteratedDeriv,LSeries.term_of_ne_zero (Nat.succ_ne_zero i),Complex.cpow_natCast]
  · intro i _
    exact ((term_contDiff f i).of_le le_top).contDiffAt

theorem coefficient_eq_iteratedDeriv_div {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (a : ℂ) {R : ℝ} (hR : 0 < R) (j : ℕ) :
    coefficient f a R j = iteratedDeriv j f a/j.factorial := by
  let r : ℝ≥0 := ⟨R,hR.le⟩
  have hs := (hf.differentiableOn.hasFPowerSeriesOnBall (R := r) (c := a) hR).hasFPowerSeriesAt
  have ha := hs.analyticAt.hasFPowerSeriesAt
  have he := hs.eq_formalMultilinearSeries ha
  change cauchyPowerSeries f a R =
    FormalMultilinearSeries.ofScalars ℂ (fun n => iteratedDeriv n f a / n.factorial) at he
  unfold coefficient
  rw [he]
  simp [smul_eq_mul]

private theorem anchor_ge_two (J : ℕ) : 2 ≤ anchor J := by
  unfold anchor
  have h : 1 ≤ (J+12)^2 := one_le_pow₀ (by omega : 1 ≤ J+12)
  omega

private theorem norm_prefix_error_on_sphere {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (J N : ℕ)
    (hN : 0 < N) (hperiod : q ∣ N) {z : ℂ} (hz : z ∈ sphere (anchor J : ℂ) 1) :
    ‖χ.LFunction z - finitePrefix (χ ·) N z‖ ≤
      (q : ℕ)*((anchor J : ℝ)+1)/(N : ℝ) := by
  have hnorm : ‖z-(anchor J : ℂ)‖ = 1 := by simpa [mem_sphere_iff_norm] using hz
  have hreal : 1 ≤ z.re := by
    have h := Complex.abs_re_le_norm (z-(anchor J : ℂ))
    rw [hnorm, Complex.sub_re, Complex.natCast_re] at h
    have ha : (2 : ℝ) ≤ (anchor J : ℝ) := by exact_mod_cast anchor_ge_two J
    linarith only [(abs_le.1 h).1,ha]
  have hmag : ‖z‖ ≤ (anchor J : ℝ)+1 := by
    calc
      ‖z‖ ≤ ‖z-(anchor J : ℂ)‖ + ‖(anchor J : ℂ)‖ := norm_le_norm_sub_add _ _
      _ = _ := by rw [hnorm, Complex.norm_natCast, _root_.add_comm]
  have h := OrderedDirichletSeries.norm_LFunction_sub_prefix_le_of_dvd
    (χ : ZMod q → ℂ) 1
    (χ.sum_eq_zero_of_ne_one hχ) (fun a => χ.norm_le_one a)
    (by norm_num : (0 : ℝ) < 1) hreal hmag hN hperiod
  simpa [finitePrefix,DirichletCharacter.LFunction,Real.rpow_neg (Nat.cast_nonneg N),div_eq_mul_inv] using h

/-- At the original Taylor anchor and outer radius, all coefficient orders
admit the same explicit error from one positive whole-period prefix. -/
theorem nonprincipal_coefficient_error {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (J N j : ℕ)
    (hN : 0 < N) (hperiod : q ∣ N) :
    ‖coefficient χ.LFunction (anchor J : ℂ) (outerRadius J) j -
      prefixCoefficient (χ ·) (anchor J) N j‖ ≤
        (q : ℕ)*((anchor J : ℝ)+1)/(N : ℝ) := by
  let f := χ.LFunction
  let g := finitePrefix (χ ·) N
  let a := (anchor J : ℂ)
  have hf : Differentiable ℂ f :=
    DirichletCharacter.differentiable_LFunction hχ
  have hg : ContDiff ℂ ⊤ g := prefix_contDiff _ _
  have hR : 0 < outerRadius J := by
    unfold outerRadius
    have ha : (2 : ℝ) ≤ (anchor J : ℝ) := by exact_mod_cast anchor_ge_two J
    linarith only [ha]
  have hdiff : DiffContOnCl ℂ (fun z => f z-g z) (ball a 1) :=
    (hf.sub (hg.differentiable (by simp))).diffContOnCl
  have htail := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j zero_lt_one hdiff
    (fun z hz => norm_prefix_error_on_sphere χ hχ J N hN hperiod hz)
  rw [iteratedDeriv_fun_sub hf.contDiff.contDiffAt (hg.of_le le_top).contDiffAt,one_pow,div_one] at htail
  rw [coefficient_eq_iteratedDeriv_div hf _ hR,
    ← prefix_iteratedDeriv_div (χ ·) (anchor J) N j, ← sub_div, norm_div]
  rw [show ‖(j.factorial : ℂ)‖ = (j.factorial : ℝ) by simp]
  exact (div_le_iff₀ (by positivity)).2 (htail.trans_eq (_root_.mul_comm _ _))

/-- Whole-period length paying for the same dyadic tail in every coefficient. -/
def prefixCutoff (q J b : ℕ) : ℕ := q*((anchor J+1)*2^b)

/-- The requested dyadic accuracy is obtained at a single explicit cutoff. -/
theorem nonprincipal_coefficient_error_dyadic {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (J b j : ℕ) :
    ‖coefficient χ.LFunction (anchor J : ℂ) (outerRadius J) j -
      prefixCoefficient (χ ·) (anchor J) (prefixCutoff q J b) j‖ ≤
        1/(2 : ℝ)^b := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hpos : 0 < prefixCutoff q J b := by unfold prefixCutoff; positivity
  have hperiod : q ∣ prefixCutoff q J b := dvd_mul_right _ _
  refine (nonprincipal_coefficient_error χ hχ J _ j hpos hperiod).trans_eq ?_
  unfold prefixCutoff
  push_cast
  field_simp

/-- The quartic entry point for the uniform analytic coefficient tail. -/
theorem coefficient_error (m J N j : ℕ) (hm : Nat.Prime (4*m+1))
    (hN : 0 < N) (hperiod : 4*m+1 ∣ N) :
    ‖coefficient (character m hm).LFunction (anchor J : ℂ) (outerRadius J) j -
      prefixCoefficient ((character m hm) ·) (anchor J) N j‖ ≤
        (4*m+1 : ℕ)*((anchor J : ℝ)+1)/(N : ℝ) := by
  letI : NeZero (4*m+1) := ⟨hm.ne_zero⟩
  exact nonprincipal_coefficient_error (character m hm) (character_ne_principal m hm) J N j hN hperiod

/-- The quartic entry point with its explicit whole-period cutoff. -/
theorem coefficient_error_dyadic (m J b j : ℕ) (hm : Nat.Prime (4*m+1)) :
    ‖coefficient (character m hm).LFunction (anchor J : ℂ) (outerRadius J) j -
      prefixCoefficient ((character m hm) ·) (anchor J) (prefixCutoff (4*m+1) J b) j‖ ≤
        1/(2 : ℝ)^b := by
  letI : NeZero (4*m+1) := ⟨hm.ne_zero⟩
  exact nonprincipal_coefficient_error_dyadic (character m hm) (character_ne_principal m hm) J b j

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticDirichletCoefficients
