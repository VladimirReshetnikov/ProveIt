import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Exact rational certificates and analytic helper functions

This module formalizes all exact rational constants, analytic properties of the cubic
`C_fun e = 4 / ((1 + 3e)(2 - 3e)^2)` and `gamma_fun e = e - 2/3 + 2 / (3 √(1 + 3e))`,
and every finite rational comparison from Sections 5–7 of `Geometry/EnclosingTetrahedron/docs/report.tex`.
-/

open Set

namespace EnclosingTetrahedron

noncomputable section

/-! ### Exact rational parameters -/

def R_val : ℝ := 3071 / 1000
def l_val : ℝ := 3069 / 1000
def b_val : ℝ := 4621 / 1000
def B0_val : ℝ := 4642 / 1000
def B1_val : ℝ := 46285 / 10000

def Hstar_cubed : ℝ := 4320 / 13
def Hbar_fn (B L : ℝ) : ℝ := (11 * B + 30 + 3 * L) / 13

def E_R : ℝ := 105970 / 1000000
def G_R : ℝ := 20023 / 1000000
def E_l : ℝ := 104446 / 1000000
def G_l : ℝ := 19509 / 1000000

def d_cap : ℝ := 7797 / 10000
def M_cap : ℝ := 756 / 1000
def a_max : ℝ := 1 + (2 * (B0_val - 3) - 3 * d_cap) / 3

def eta_new : ℝ := 56069 / 100000
def z_new : ℝ := 9455 / 10000
def c0_new : ℝ := 1764 / 1000
def h_star : ℝ := 1 - M_cap * (1 - z_new)
def sigma_new : ℝ := (h_star - eta_new) / z_new
def kappa_new : ℝ := 3 / R_val
def lam_new : ℝ := eta_new + 2 * sigma_new - 1
def c_new : ℝ := 2 * sigma_new - eta_new

def h0_floor : ℝ := 692649 / 100000
def Hbar_val : ℝ := Hbar_fn B1_val R_val
def Delta_val : ℝ := Hbar_val - h0_floor
def H_max_val : ℝ := h0_floor + 4 * Delta_val
def x_ratio : ℝ := H_max_val / h0_floor
def mu_val : ℝ := (1 + x_ratio + x_ratio ^ 2) * (Delta_val / h0_floor)
def delta_bound : ℝ := 80 / 1000

/-! ### The cubic `C_fun` and `gamma_fun` -/

/-- `C_fun e = 4 / ((1 + 3e)(2 - 3e)^2)` from Lemma 4 (`lem:oldcontact`). -/
def C_fun (e : ℝ) : ℝ := 4 / ((1 + 3 * e) * (2 - 3 * e) ^ 2)

/-- `gamma_fun e = e - 2/3 + 2 / (3 √(1 + 3e))` from Lemma 4 (`lem:oldcontact`). -/
def gamma_fun (e : ℝ) : ℝ := e - 2 / 3 + 2 / (3 * Real.sqrt (1 + 3 * e))

theorem C_denom_expand (e : ℝ) :
    (1 + 3 * e) * (2 - 3 * e) ^ 2 = 4 - 27 * e ^ 2 + 27 * e ^ 3 := by
  ring

theorem C_denom_pos {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 6) :
    0 < (1 + 3 * e) * (2 - 3 * e) ^ 2 := by
  have h1 : 0 < 1 + 3 * e := by linarith
  have h2 : 0 < 2 - 3 * e := by linarith
  positivity

theorem C_fun_zero : C_fun 0 = 1 := by
  norm_num [C_fun]

theorem C_fun_one_sixth : C_fun (1 / 6) = 32 / 27 := by
  norm_num [C_fun]

theorem C_fun_strictMonoOn : StrictMonoOn C_fun (Icc 0 (1 / 6)) := by
  intro a ha b hb hab
  unfold C_fun
  have hda : 0 < (1 + 3 * a) * (2 - 3 * a) ^ 2 := C_denom_pos ha.1 ha.2
  have hdb : 0 < (1 + 3 * b) * (2 - 3 * b) ^ 2 := C_denom_pos hb.1 hb.2
  refine div_lt_div_of_pos_left (by norm_num) hdb ?_
  rw [C_denom_expand, C_denom_expand]
  have hdiff :
      (4 - 27 * a ^ 2 + 27 * a ^ 3) - (4 - 27 * b ^ 2 + 27 * b ^ 3) =
        27 * (b - a) * ((a + b) - (a ^ 2 + a * b + b ^ 2)) := by ring
  have hpos1 : 0 < b - a := sub_pos.mpr hab
  have hpos2 : 0 < (a + b) - (a ^ 2 + a * b + b ^ 2) := by
    have ha1 := ha.1; have ha2 := ha.2; have hb1 := hb.1; have hb2 := hb.2
    nlinarith
  nlinarith

theorem C_fun_continuousOn : ContinuousOn C_fun (Icc 0 (1 / 6)) := by
  intro e he
  unfold C_fun
  refine ContinuousWithinAt.div continuousWithinAt_const ?_ (C_denom_pos he.1 he.2).ne'
  fun_prop

theorem exists_unique_e_of_rho {ρ : ℝ} (h1 : 1 ≤ ρ) (h2 : ρ < 32 / 27) :
    ∃! e : ℝ, e ∈ Ico 0 (1 / 6) ∧ C_fun e = ρ := by
  have hmem : ρ ∈ Icc (C_fun 0) (C_fun (1 / 6)) := by
    rw [C_fun_zero, C_fun_one_sixth]
    exact ⟨h1, h2.le⟩
  obtain ⟨e, he_icc, he_eq⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 6) C_fun_continuousOn hmem
  have he_lt : e < 1 / 6 := lt_of_le_of_ne he_icc.2 fun h => by
    rw [h, C_fun_one_sixth] at he_eq
    linarith
  refine ⟨e, ⟨⟨he_icc.1, he_lt⟩, he_eq⟩, ?_⟩
  rintro e' ⟨he'_ico, he'_eq⟩
  exact C_fun_strictMonoOn.injOn ⟨he'_ico.1, he'_ico.2.le⟩ he_icc (he'_eq.trans he_eq.symm)

theorem gamma_fun_eq_mul_sqrt {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 6) :
    gamma_fun e = (2 / 3 - e) * (Real.sqrt (C_fun e) - 1) := by
  unfold gamma_fun C_fun
  have h1 : 0 < 1 + 3 * e := by linarith
  have h2 : 0 < 2 - 3 * e := by linarith
  have hsqrt : Real.sqrt (4 / ((1 + 3 * e) * (2 - 3 * e) ^ 2)) =
      2 / (Real.sqrt (1 + 3 * e) * (2 - 3 * e)) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_mul h1.le, Real.sqrt_sq h2.le]
    have : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]
  rw [hsqrt]
  set s := Real.sqrt (1 + 3 * e)
  set d := 2 - 3 * e
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hd_ne : d ≠ 0 := h2.ne'
  have h23 : 2 / 3 - e = d / 3 := by dsimp [d]; ring
  rw [h23]
  have hrhs : d / 3 * (2 / (s * d) - 1) = 2 / (3 * s) - d / 3 := by
    field_simp [hs_ne, hd_ne]
  rw [hrhs]
  dsimp [d]
  ring

theorem gamma_fun_nonneg {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1 / 6) : 0 ≤ gamma_fun e := by
  rw [gamma_fun_eq_mul_sqrt he0 he1]
  have hC : 1 ≤ C_fun e := by
    rcases eq_or_lt_of_le he0 with rfl | hpos
    · rw [C_fun_zero]
    · rw [← C_fun_zero]
      exact (C_fun_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨he0, he1⟩ hpos).le
  have hsq : 1 ≤ Real.sqrt (C_fun e) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hC
  nlinarith

theorem gamma_fun_le_self {e : ℝ} (he0 : 0 ≤ e) : gamma_fun e ≤ e := by
  unfold gamma_fun
  have h1 : 1 ≤ Real.sqrt (1 + 3 * e) :=
    Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by linarith))
  have hpos : 0 < 3 * Real.sqrt (1 + 3 * e) := by linarith
  have hdiv : 2 / (3 * Real.sqrt (1 + 3 * e)) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ hpos (by norm_num)]
    linarith
  linarith

theorem gamma_fun_strictMonoOn : StrictMonoOn gamma_fun (Icc 0 (1 / 6)) := by
  intro a ha b hb hab
  unfold gamma_fun
  have ha1 : 0 < 1 + 3 * a := by linarith [ha.1]
  have hb1 : 0 < 1 + 3 * b := by linarith [hb.1]
  set sa := Real.sqrt (1 + 3 * a)
  set sb := Real.sqrt (1 + 3 * b)
  have hsa : 1 ≤ sa := Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by linarith [ha.1]))
  have hsb : 1 ≤ sb := Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by linarith [hb.1]))
  have hsa_pos : 0 < sa := by linarith
  have hsb_pos : 0 < sb := by linarith
  have hlt : sa < sb := Real.sqrt_lt_sqrt ha1.le (by linarith)
  have hprod : 2 < (sa + sb) * sa * sb := by
    have h1 : 1 < sa * sb := by nlinarith
    have h2 : 2 < sa + sb := by linarith
    nlinarith
  have hsq : sb ^ 2 - sa ^ 2 = 3 * (b - a) := by
    rw [Real.sq_sqrt hb1.le, Real.sq_sqrt ha1.le]; ring
  have hsum_pos : 0 < sa + sb := by linarith
  have hdiff :
      (b - 2 / 3 + 2 / (3 * sb)) - (a - 2 / 3 + 2 / (3 * sa)) =
      (b - a) * (1 - 2 / ((sa + sb) * sa * sb)) := by
    have h1 : 2 / (3 * sb) - 2 / (3 * sa) = -(2 * (sb - sa)) / (3 * sa * sb) := by
      field_simp [hsa_pos.ne', hsb_pos.ne']; ring
    have h2 : sb - sa = 3 * (b - a) / (sa + sb) := by
      rw [eq_div_iff hsum_pos.ne']; nlinarith [hsq]
    have h3 : (b - 2 / 3 + 2 / (3 * sb)) - (a - 2 / 3 + 2 / (3 * sa)) =
        (b - a) + (2 / (3 * sb) - 2 / (3 * sa)) := by ring
    rw [h3, h1, h2]
    field_simp [hsa_pos.ne', hsb_pos.ne', hsum_pos.ne']
    ring
  have hsub_pos : 0 < 1 - 2 / ((sa + sb) * sa * sb) := by
    rw [sub_pos, div_lt_one (by positivity)]
    exact hprod
  have : 0 < (b - a) * (1 - 2 / ((sa + sb) * sa * sb)) :=
    mul_pos (sub_pos.mpr hab) hsub_pos
  linarith

theorem gamma_lt_of_sq_gt {e G : ℝ} (he : 0 ≤ e) (hpos : 0 < G + 2 / 3 - e)
    (hsq : 4 < 9 * (1 + 3 * e) * (G + 2 / 3 - e) ^ 2) : gamma_fun e < G := by
  unfold gamma_fun
  have h1 : 0 < 1 + 3 * e := by linarith
  have hs : 0 < Real.sqrt (1 + 3 * e) := Real.sqrt_pos.mpr h1
  have hlt : 2 < 3 * Real.sqrt (1 + 3 * e) * (G + 2 / 3 - e) := by
    have hsq' : (2 : ℝ) ^ 2 < (3 * Real.sqrt (1 + 3 * e) * (G + 2 / 3 - e)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt h1.le]
      linarith
    nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 3) hs) hpos]
  have hdiv : 2 / (3 * Real.sqrt (1 + 3 * e)) < G + 2 / 3 - e := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  linarith

/-! ### Exact rational certificate checks (report table + proposition margins) -/

theorem cert_Hstar_gt_Hbar_b_R : Hbar_fn b_val R_val ^ 3 < Hstar_cubed := by
  norm_num [Hbar_fn, b_val, R_val, Hstar_cubed]

theorem cert_C_E_R : (R_val / 3) ^ 3 < C_fun E_R := by
  norm_num [R_val, C_fun, E_R]

theorem cert_G_R_pos : 0 < G_R + 2 / 3 - E_R := by
  norm_num [G_R, E_R]

theorem cert_G_R_sq : 4 < 9 * (1 + 3 * E_R) * (G_R + 2 / 3 - E_R) ^ 2 := by
  norm_num [G_R, E_R]

theorem cert_old_R :
    R_val < R_val * ((1 / 3 + E_R - 2 * G_R) * B0_val - (3 * E_R - 2 * G_R) * R_val) := by
  norm_num [R_val, E_R, G_R, B0_val]

theorem cert_C_E_l : (l_val / 3) ^ 3 < C_fun E_l := by
  norm_num [l_val, C_fun, E_l]

theorem cert_G_l_pos : 0 < G_l + 2 / 3 - E_l := by
  norm_num [G_l, E_l]

theorem cert_G_l_sq : 4 < 9 * (1 + 3 * E_l) * (G_l + 2 / 3 - E_l) ^ 2 := by
  norm_num [G_l, E_l]

theorem cert_old_l :
    R_val < l_val * ((1 / 3 + E_l - 2 * G_l) * b_val - (3 * E_l - 2 * G_l) * l_val) := by
  norm_num [R_val, l_val, E_l, G_l, b_val]

theorem cert_d_cap : (3 + d_cap) ^ 3 < 54 := by
  norm_num [d_cap]

theorem cert_M_cap : 1 + a_max < M_cap * l_val := by
  norm_num [a_max, B0_val, d_cap, M_cap, l_val]

theorem cert_prop_new_theta1 : (1 + eta_new - sigma_new) ^ 3 < 2 * kappa_new ^ 3 := by
  norm_num [eta_new, sigma_new, h_star, M_cap, z_new, kappa_new, R_val]

theorem cert_prop_new_theta1_pos : 0 < 1 + eta_new - sigma_new := by
  norm_num [eta_new, sigma_new, h_star, M_cap, z_new]

theorem cert_prop_new_theta2 :
    (eta_new + c0_new) ^ 3 < kappa_new ^ 3 * c0_new * (1 + c0_new) ^ 2 := by
  norm_num [eta_new, c0_new, kappa_new, R_val]

theorem cert_prop_new_theta2z : h_star ^ 3 < kappa_new ^ 3 * z_new := by
  norm_num [h_star, M_cap, z_new, kappa_new, R_val]

theorem cert_sigma_lt_M : sigma_new < M_cap := by
  norm_num [sigma_new, h_star, M_cap, z_new, eta_new]

theorem cert_lam_new_eq : lam_new = 76169679 / 189100000 := by
  norm_num [lam_new, eta_new, sigma_new, h_star, M_cap, z_new]

theorem cert_c_new_eq : c_new = 53216721 / 189100000 := by
  norm_num [c_new, eta_new, sigma_new, h_star, M_cap, z_new]

theorem cert_quad_l : R_val < l_val * (lam_new * B1_val - c_new * l_val) := by
  rw [cert_lam_new_eq, cert_c_new_eq]
  norm_num [R_val, l_val, B1_val]

theorem cert_quad_R : R_val < R_val * (lam_new * B1_val - c_new * R_val) := by
  rw [cert_lam_new_eq, cert_c_new_eq]
  norm_num [R_val, B1_val]

theorem cert_h0_floor : h0_floor ^ 3 < Hstar_cubed := by
  norm_num [h0_floor, Hstar_cubed]

theorem cert_Hbar_eq : Hbar_val = 180253 / 26000 := by
  norm_num [Hbar_val, Hbar_fn, B1_val, R_val]

theorem cert_H_max_eq : H_max_val = 9037289 / 1300000 := by
  rw [H_max_val, Delta_val, cert_Hbar_eq]
  norm_num [h0_floor]

theorem cert_Delta_pos : 0 < Delta_val := by
  rw [Delta_val, cert_Hbar_eq]
  norm_num [h0_floor]

theorem cert_x_cubed_lt_C : x_ratio ^ 3 < C_fun (1 / 20) := by
  rw [x_ratio, cert_H_max_eq]
  norm_num [h0_floor, C_fun]

theorem cert_delta_sq :
    (11 * H_max_val / 20) ^ 2 * (80 / 513) * mu_val < delta_bound ^ 2 := by
  rw [mu_val, x_ratio, Delta_val, cert_H_max_eq, cert_Hbar_eq]
  norm_num [h0_floor, delta_bound]

theorem cert_final_contradiction :
    R_val < (h0_floor / 48 - delta_bound) * l_val + (5 * h0_floor / 48 - delta_bound) * b_val := by
  norm_num [R_val, h0_floor, delta_bound, l_val, b_val]

theorem cert_final_coeff1_pos : 0 < h0_floor / 48 - delta_bound := by
  norm_num [h0_floor, delta_bound]

theorem cert_final_coeff2_pos : 0 < 5 * h0_floor / 48 - delta_bound := by
  norm_num [h0_floor, delta_bound]

end

end EnclosingTetrahedron
