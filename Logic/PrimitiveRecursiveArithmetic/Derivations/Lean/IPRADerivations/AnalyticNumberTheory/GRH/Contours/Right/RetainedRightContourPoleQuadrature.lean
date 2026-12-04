import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourQuadrature
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Explicit right-contour quadrature costs for each root occurrence -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourPoleQuadrature

open Set MeasureTheory Complex
open OneSidedPerronInversion (eulerPoint eulerPoint_re)
open OneSidedHorizontalError (smoothingKernel)
open OneSidedRightEdgeError (kernel_norm_right)
open scoped Interval BigOperators

/-- Bound the change of a complex product using the two factor changes. -/
theorem mul_difference (a b c d : ℂ) :
    ‖a*b-c*d‖ ≤ ‖a-c‖*‖b‖+‖c‖*‖b-d‖ := by
  rw [show a*b-c*d = (a-c)*b+c*(b-d) by ring,← norm_mul,← norm_mul]
  exact norm_add_le _ _

private theorem norm_euler_difference (t u : ℝ) : ‖eulerPoint t-eulerPoint u‖ = |t-u| := by
  have eq : eulerPoint t-eulerPoint u = ((t-u : ℝ) : ℂ)*Complex.I := by
    apply Complex.ext <;> simp [eulerPoint,Complex.mul_re,Complex.mul_im]
  rw [eq,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

/-- A reciprocal modulus on points separated from zero. -/
theorem inv_difference (a b : ℂ) (η : ℝ) (hη : 0 < η)
    (ha : η ≤ ‖a‖) (hb : η ≤ ‖b‖) :
    ‖a⁻¹-b⁻¹‖ ≤ ‖a-b‖/η^2 := by
  have ha' := hη.trans_le ha
  have hb' := hη.trans_le hb
  have na := norm_pos_iff.mp ha'
  have nb := norm_pos_iff.mp hb'
  rw [show a⁻¹-b⁻¹ = (b-a)/(a*b) by field_simp [na,nb],norm_div,norm_sub_rev,norm_mul]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hη _)
    (by rw [pow_two]; exact mul_le_mul ha hb hη.le ha'.le)

/-- The reciprocal magnitude paid by a lower norm bound. -/
theorem inv_cap (a : ℂ) (η : ℝ) (hη : 0 < η) (ha : η ≤ ‖a‖) :
    ‖a⁻¹‖ ≤ 1/η := by
  rw [norm_inv,inv_eq_one_div]
  exact one_div_le_one_div_of_le hη ha

private theorem norm_exp_real (x : ℝ) : ‖Complex.exp (Complex.I*(x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

private theorem exp_difference (a b : ℝ) :
    ‖Complex.exp (Complex.I*(a : ℂ))-Complex.exp (Complex.I*(b : ℂ))‖ ≤ |a-b| := by
  have h : Complex.I*(a : ℂ) = Complex.I*((a-b : ℝ) : ℂ)+Complex.I*(b : ℂ) := by
    rw [Complex.ofReal_sub]
    ring
  calc
    _ = ‖(Complex.exp (Complex.I*((a-b : ℝ) : ℂ))-1)*Complex.exp (Complex.I*(b : ℂ))‖ := by
      conv_lhs => rw [h,Complex.exp_add]
      rw [sub_mul,_root_.one_mul]
    _ = ‖Complex.exp (Complex.I*((a-b : ℝ) : ℂ))-1‖ := by
      rw [norm_mul,norm_exp_real,mul_one]
    _ ≤ _ := by simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a-b)

private noncomputable def power (N : ℕ) (t : ℝ) : ℂ := (N : ℂ)^(eulerPoint t+1)

private theorem power_phase (N : ℕ) (hN : 0 < N) (t : ℝ) :
    power N t = (N : ℂ)^3*Complex.exp (Complex.I*((t*Real.log N : ℝ) : ℂ)) := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  have hr : 0 ≤ (N : ℝ) := by positivity
  have e : eulerPoint t+1 = (3 : ℂ)+(t : ℂ)*Complex.I := by unfold eulerPoint; ring
  rw [power,e,Complex.cpow_add _ _ hn,show (3 : ℂ) = ((3 : ℕ) : ℂ) from rfl,
    Complex.cpow_natCast,Complex.cpow_def_of_ne_zero hn]
  have hcast : (N : ℂ) = ((N : ℝ) : ℂ) := by exact_mod_cast (rfl : (N : ℝ) = N)
  rw [hcast,← Complex.ofReal_log hr]
  simp only [Complex.ofReal_mul]
  ring_nf

private theorem power_norm (N : ℕ) (hN : 0 < N) (t : ℝ) : ‖power N t‖ = (N : ℝ)^3 := by
  rw [power_phase N hN,norm_mul,norm_pow,Complex.norm_natCast,norm_exp_real,mul_one]

private theorem power_change (N : ℕ) (hN : 0 < N) (t u : ℝ) :
    ‖power N t-power N u‖ ≤ (N : ℝ)^4*|t-u| := by
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast hN
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog₀ := Real.log_nonneg hN₁
  have hlog : |Real.log N| ≤ (N : ℝ) := by
    rw [abs_of_nonneg hlog₀]
    linarith [Real.log_le_sub_one_of_pos hN₀]
  rw [power_phase N hN t,power_phase N hN u,← mul_sub,norm_mul,norm_pow,Complex.norm_natCast]
  calc
    _ ≤ (N : ℝ)^3*|t*Real.log N-u*Real.log N| :=
      mul_le_mul_of_nonneg_left (exp_difference _ _) (by positivity)
    _ = (N : ℝ)^3*(|t-u| *|Real.log N|) := by rw [← sub_mul,abs_mul]
    _ ≤ (N : ℝ)^3*(|t-u| *(N : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (abs_nonneg _)) (by positivity)
    _ = _ := by ring

private theorem euler_norms (t : ℝ) : 1 ≤ ‖eulerPoint t‖ ∧ 1 ≤ ‖eulerPoint t+1‖ := by
  constructor
  · have h := Complex.abs_re_le_norm (eulerPoint t)
    norm_num [eulerPoint_re] at h
    linarith
  · have h := Complex.abs_re_le_norm (eulerPoint t+1)
    norm_num [Complex.add_re,eulerPoint_re] at h
    linarith

private noncomputable def denInverse (t : ℝ) : ℂ := (eulerPoint t)⁻¹*(eulerPoint t+1)⁻¹

private theorem denInverse_norm (t : ℝ) : ‖denInverse t‖ ≤ 1 := by
  rw [denInverse,norm_mul,show (1 : ℝ) = (1/1)*(1/1) by norm_num]
  exact mul_le_mul (inv_cap _ 1 zero_lt_one (euler_norms t).1)
    (inv_cap _ 1 zero_lt_one (euler_norms t).2) (norm_nonneg _) (by positivity)

private theorem denInverse_change (t u : ℝ) :
    ‖denInverse t-denInverse u‖ ≤ 2*|t-u| := by
  have a := inv_difference (eulerPoint t) (eulerPoint u) 1 zero_lt_one
    (euler_norms t).1 (euler_norms u).1
  have b := inv_difference (eulerPoint t+1) (eulerPoint u+1) 1 zero_lt_one
    (euler_norms t).2 (euler_norms u).2
  rw [show eulerPoint t+1-(eulerPoint u+1) = eulerPoint t-eulerPoint u by ring] at b
  simp only [norm_euler_difference,one_pow,div_one] at a b
  have c := inv_cap (eulerPoint t+1) 1 zero_lt_one (euler_norms t).2
  have d := inv_cap (eulerPoint u) 1 zero_lt_one (euler_norms u).1
  simp only [div_one] at c d
  calc
    _ ≤ ‖(eulerPoint t)⁻¹-(eulerPoint u)⁻¹‖*‖(eulerPoint t+1)⁻¹‖+
        ‖(eulerPoint u)⁻¹‖*‖(eulerPoint t+1)⁻¹-(eulerPoint u+1)⁻¹‖ := mul_difference _ _ _ _
    _ ≤ |t-u| *1+1*|t-u| := add_le_add
      (mul_le_mul a c (norm_nonneg _) (abs_nonneg _)) (mul_le_mul d b (norm_nonneg _) zero_le_one)
    _ = _ := by ring

/-- The actual smoothing kernel on Re = 2 has a polynomial Lipschitz
bound in the integer endpoints and interval length. -/
theorem kernel_lipschitz (y h : ℕ) (hy : 0 < y) (hh : 0 < h) (t u : ℝ) :
    let Y := y+h
    let K := fun v => smoothingKernel y Y h (eulerPoint v)
    ‖K t-K u‖ ≤ (3*((Y : ℝ)^4+(y : ℝ)^4)/(h : ℝ))*|t-u| := by
  let Y := y+h
  let A := fun v => power Y v-power y v
  let K := fun v => smoothingKernel y Y h (eulerPoint v)
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  have hY : 0 < Y := Nat.add_pos_left hy _
  have ae (v : ℝ) : K v = (A v*denInverse v)/(h : ℂ) := by
    simp only [K,smoothingKernel,A,power,denInverse,Complex.ofReal_natCast,div_eq_mul_inv,mul_inv_rev]
    ring
  have an (v : ℝ) : ‖A v‖ ≤ (Y : ℝ)^3+(y : ℝ)^3 := by
    exact (norm_sub_le _ _).trans_eq (by rw [power_norm Y hY,power_norm y hy])
  have ad : ‖A t-A u‖ ≤ ((Y : ℝ)^4+(y : ℝ)^4)*|t-u| := by
    rw [show A t-A u = (power Y t-power Y u)-(power y t-power y u) by dsimp [A]; ring]
    exact (norm_sub_le _ _).trans ((add_le_add (power_change Y hY _ _) (power_change y hy _ _)).trans_eq (by ring))
  have hpow (N : ℕ) (hn : 0 < N) : (N : ℝ)^3 ≤ (N : ℝ)^4 := by
    rw [show (4 : ℕ) = 3+1 from rfl,pow_succ]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hn)
  have cube_le := add_le_add (hpow Y hY) (hpow y hy)
  change ‖K t-K u‖ ≤ _
  rw [ae t,ae u,← sub_div,norm_div,Complex.norm_natCast]
  calc
    _ ≤ (‖A t-A u‖*‖denInverse t‖+‖A u‖*‖denInverse t-denInverse u‖)/(h : ℝ) :=
      div_le_div_of_nonneg_right (mul_difference _ _ _ _) hh'.le
    _ ≤ ((((Y : ℝ)^4+(y : ℝ)^4)*|t-u|)*1+((Y : ℝ)^4+(y : ℝ)^4)*(2*|t-u|))/(h : ℝ) :=
      div_le_div_of_nonneg_right
        (add_le_add (mul_le_mul ad (denInverse_norm t) (norm_nonneg _) (by positivity))
          (mul_le_mul ((an u).trans cube_le) (denInverse_change t u) (norm_nonneg _) (by positivity))) hh'.le
    _ = _ := by ring


/-- Each index contributes one pole, allowing repeated root values. -/
noncomputable def poleSum {ι : Type*} (roots : Finset ι) (α : ι → ℂ) (t : ℝ) : ℂ :=
  ∑ i ∈ roots, (eulerPoint t-α i)⁻¹

theorem pole_sum_cap {ι : Type*} (roots : Finset ι) (α : ι → ℂ) (η t : ℝ) (hη : 0 < η)
    (ht : ∀ i ∈ roots, η ≤ ‖eulerPoint t-α i‖) :
    ‖poleSum roots α t‖ ≤ (roots.card : ℝ)/η := by
  calc
    _ ≤ ∑ i ∈ roots, ‖(eulerPoint t-α i)⁻¹‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ roots, 1/η := Finset.sum_le_sum fun i hi => inv_cap _ η hη (ht i hi)
    _ = _ := by simp [nsmul_eq_mul,div_eq_mul_inv]

theorem pole_sum_change {ι : Type*} (roots : Finset ι) (α : ι → ℂ) (η t u : ℝ) (hη : 0 < η)
    (ht : ∀ i ∈ roots, η ≤ ‖eulerPoint t-α i‖) (hu : ∀ i ∈ roots, η ≤ ‖eulerPoint u-α i‖) :
    ‖poleSum roots α t-poleSum roots α u‖ ≤ ((roots.card : ℝ)/η^2)*|t-u| := by
  rw [poleSum,poleSum,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ roots, ‖(eulerPoint t-α i)⁻¹-(eulerPoint u-α i)⁻¹‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ roots, |t-u|/η^2 := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [sub_sub_sub_cancel_right,norm_euler_difference] using
        inv_difference _ _ η hη (ht i hi) (hu i hi)
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]; ring

/-- A uniform root clearance gives a concrete modulus of the weighted pole sum. -/
theorem weighted_pole_sum_change {ι : Type*} (roots : Finset ι) (α : ι → ℂ)
    (y h : ℕ) (hy : 0 < y) (hh : 0 < h) (η t u : ℝ) (hη : 0 < η)
    (ht : ∀ i ∈ roots, η ≤ ‖eulerPoint t-α i‖) (hu : ∀ i ∈ roots, η ≤ ‖eulerPoint u-α i‖) :
    let Y := y+h
    let K := fun v => smoothingKernel y Y h (eulerPoint v)
    let F := fun v => Complex.I*K v*poleSum roots α v
    let L := (3*((Y : ℝ)^4+(y : ℝ)^4)/(h : ℝ))*((roots.card : ℝ)/η) +
      (Y : ℝ)^2*((roots.card : ℝ)/η^2)
    ‖F t-F u‖ ≤ L*|t-u| := by
  let Y := y+h
  let K := fun v => smoothingKernel y Y h (eulerPoint v)
  let g := poleSum roots α
  let L := 3*((Y : ℝ)^4+(y : ℝ)^4)/(h : ℝ)
  let B := (roots.card : ℝ)/η
  let C := (roots.card : ℝ)/η^2
  change ‖Complex.I*K t*g t-Complex.I*K u*g u‖ ≤ (L*B+(Y : ℝ)^2*C)*|t-u|
  rw [show Complex.I*K t*g t-Complex.I*K u*g u = Complex.I*(K t*g t-K u*g u) by ring,
    norm_mul,Complex.norm_I,_root_.one_mul]
  have hk := kernel_lipschitz y h hy hh t u
  have hg := pole_sum_change roots α η t u hη ht hu
  have hkn : ‖K u‖ ≤ (Y : ℝ)^2 := by
    have hy' : 0 < (y : ℝ) := by exact_mod_cast hy
    have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
    exact kernel_norm_right hy' hh' (by simp [Y]) u
  calc
    _ ≤ ‖K t-K u‖*‖g t‖+‖K u‖*‖g t-g u‖ := mul_difference _ _ _ _
    _ ≤ L*|t-u| *B+(Y : ℝ)^2*(C*|t-u|) := add_le_add
      (mul_le_mul hk (pole_sum_cap roots α η t hη ht) (norm_nonneg _) (by positivity))
      (mul_le_mul hkn hg (norm_nonneg _) (by positivity))
    _ = _ := by ring

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open RetainedRightContourQuadrature (sampledWindow sampled_window_error)

variable {n : ℕ}

/-- Apply the actual right-window quadrature to a sum over the returned
root indices once their continuous clearance is supplied. -/
theorem sampled_window_poles_error {ι : Type*} (p y h S H U : PTm n) (e : Fin n → ℕ)
    (roots : Finset ι) (α : ι → ℂ) (η : ℝ)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e) (hS : 0 < termValue S e)
    (hU : termValue U e ≤ termValue S e*termValue H e) (hη : 0 < η)
    (hclear : ∀ t ∈ Icc (-(termValue U e : ℝ)/termValue S e) ((termValue U e : ℝ)/termValue S e),
      ∀ i ∈ roots, η ≤ ‖eulerPoint t-α i‖) :
    let s := termValue S e
    let u := termValue U e
    let T := (u : ℝ)/s
    let Y := termValue y e+termValue h e
    let B := (roots.card : ℝ)/η
    let L := (3*((Y : ℝ)^4+(termValue y e : ℝ)^4)/(termValue h e : ℝ))*B +
      (Y : ℝ)^2*((roots.card : ℝ)/η^2)
    let g := poleSum roots α
    let F := fun t => Complex.I*smoothingKernel (termValue y e) Y (termValue h e) (eulerPoint t)*g t
    ‖(∫ t in -T..T, F t) - sampledWindow p y h S H U e g‖ ≤
      (2*(u : ℝ))*(L/(s : ℝ)^2+
        B*((Y : ℝ)^3+(termValue y e : ℝ)^3)/
          (6*(termValue h e : ℝ)*s*(2 : ℝ)^(termValue p e))) := by
  let T := (termValue U e : ℝ)/termValue S e
  let Y := termValue y e+termValue h e
  let B := (roots.card : ℝ)/η
  let L := (3*((Y : ℝ)^4+(termValue y e : ℝ)^4)/(termValue h e : ℝ))*B +
    (Y : ℝ)^2*((roots.card : ℝ)/η^2)
  let g := poleSum roots α
  let F := fun t => Complex.I*smoothingKernel (termValue y e) Y (termValue h e) (eulerPoint t)*g t
  have hL : 0 ≤ L := by positivity
  have clear (t : ℝ) (ht : t ∈ Icc (-T) T) :
      ∀ i ∈ roots, η ≤ ‖eulerPoint t-α i‖ :=
    hclear t (by simpa only [T,neg_div] using ht)
  have hlip (t : ℝ) (ht : t ∈ Icc (-T) T) (v : ℝ) (hv : v ∈ Icc (-T) T) :
      ‖F t-F v‖ ≤ L*|t-v| :=
    weighted_pole_sum_change roots α _ _ hy hh η t v hη (clear t ht) (clear v hv)
  have hc : ContinuousOn F (Icc (-T) T) := by
    apply (show LipschitzOnWith ⟨L,hL⟩ F (Icc (-T) T) from ?_).continuousOn
    exact lipschitzOnWith_iff_dist_le_mul.2 (fun t ht v hv => by
      change dist (F t) (F v) ≤ L*dist t v
      simpa only [dist_eq_norm,Real.norm_eq_abs] using hlip t ht v hv)
  exact sampled_window_error p y h S H U e g B L hy hh hS hU hL hc hlip
    (fun t ht => pole_sum_cap roots α η t hη (clear t ht))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourPoleQuadrature
