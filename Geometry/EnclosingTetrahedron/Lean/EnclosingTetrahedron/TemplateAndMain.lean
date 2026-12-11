import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Sqrt
import EnclosingTetrahedron.DirectionalBounds

/-!
# Barycentric Cap, Averaged Star Contacts, Theorem 1, and Unit Cube Lower Bound

This module formalizes Sections 6–8 of `report.tex`:
- **Section 6**: **Lemma 6** (`barycentric_cap`: every `x ∈ K` has barycentric coordinate
  `< M_cap = 0.756` in `oppTet K`) and **Proposition 7** (`improved_B_bound`: `B_param K < B1_val`).
- **Section 7**: Template `U_template i`, explicit star-contact geometry (`starTet_eq_vadd_smul`,
  `starCentroidTet_eq`), **Lemma 8** (`template_inclusions`), mean-deficit Cauchy–Schwarz bound,
  and **Theorem 1** (`enclosing_tetrahedron_bound`: `0 < minEnclosingVol K` and
  `minEnclosingVol K < (27000 / 3071) * (volume K).toReal`).
- **Section 8**: Unit cube lower endpoint (`unitCube_minEnclosingVol`: `minEnclosingVol unitCube01 = 9/2`).
-/

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace Pointwise

namespace EnclosingTetrahedron

noncomputable section

/-! ### Section 6: Barycentric cap (Lemma 6) and improved width bound (Proposition 7) -/

/-- **Lemma 6 (Cap from individual stars):**
Under the initial localization `l_val < L_param K ≤ R_val` and `b_val < B_param K < B0_val`,
every `x ∈ K` has barycentric coordinate `y_i(x) = (baryP i x + aParam K i) / L_param K < M_cap`
in the opposite supporting tetrahedron `oppTet K`. -/
theorem barycentric_cap {K : Set (Rd 3)} (hKcomp : IsCompact K) (hPK : P_tet ⊆ K)
    (hKS : K ⊆ S_tet) (hmin : minEnclosingVol K = 72)
    (hsup_v : ∀ i : Fin 4, supportFun K (vertP i) = 3)
    (hlL : l_val < L_param K) (hBB0 : B_param K < B0_val)
    (i : Fin 4) {x : Rd 3} (hx : x ∈ K) :
    (baryP i x + aParam K i) / L_param K < M_cap := by
  have hKne : K.Nonempty := ⟨0, hPK zero_mem_P_tet⟩
  have hd_gt : ∀ j : Fin 4, d_cap < dParam K j := fun j =>
    (degree_lower_bound hKcomp hPK hmin hsup_v j).2
  have hsum_d : ∑ j : Fin 4, dParam K j = 2 * (B_param K - 3) := sum_dParam_eq hKcomp hKne
  have hd_i_lt : dParam K i < 2 * (B0_val - 3) - 3 * d_cap := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => dParam K j) (Finset.mem_univ i)
    have hothers : 3 * d_cap < ∑ j ∈ Finset.univ.erase i, dParam K j := by
      have hcard : (Finset.univ.erase i).card = 3 := by simp
      have hlt : ∑ _j ∈ Finset.univ.erase i, d_cap < ∑ j ∈ Finset.univ.erase i, dParam K j :=
        Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) (fun j _ => hd_gt j)
      simpa [Finset.sum_const, hcard] using hlt
    linarith
  -- At a maximizer `x_i ∈ K` of `⟪-vertP i, ·⟫`, `baryP i x_i = -aParam K i` and `baryP j x_i ≤ 1`.
  obtain ⟨x_i, hx_iK, hx_i_att⟩ := supportFun_attained hKcomp hKne (-vertP i)
  have hbij_ge : ∀ j ∈ Finset.univ.erase i, aParam K i - 1 ≤ bParam K i j := by
    intro j _
    have hle_j : baryP j x_i ≤ 1 := baryP_le_one_of_mem_S_tet (hKS hx_iK) j
    have hinner := inner_le_supportFun hKcomp hx_iK (-(vertP i + vertP j))
    have heq : ⟪-(vertP i + vertP j), x_i⟫ = 2 - 4 * (baryP i x_i + baryP j x_i) := by
      simp only [baryP, inner_neg_left, inner_add_left]; ring
    have hbi : baryP i x_i = -aParam K i := by
      simp only [baryP, aParam]
      rw [inner_neg_left] at hx_i_att
      linarith
    rw [heq, hbi] at hinner
    dsimp only [bParam]
    linarith
  have h3a_le : 3 * (aParam K i - 1) ≤ dParam K i := by
    have hcard : (Finset.univ.erase i).card = 3 := by simp
    calc 3 * (aParam K i - 1) = ∑ _j ∈ Finset.univ.erase i, (aParam K i - 1) := by
          simp [Finset.sum_const, hcard]; ring
      _ ≤ ∑ j ∈ Finset.univ.erase i, bParam K i j := Finset.sum_le_sum hbij_ge
      _ = dParam K i := rfl
  have ha_lt : aParam K i < a_max := by dsimp [a_max]; linarith
  have hbx_le1 : baryP i x ≤ 1 := baryP_le_one_of_mem_S_tet (hKS hx) i
  have hL_pos : 0 < L_param K := lt_trans (by norm_num [l_val]) hlL
  rw [div_lt_iff₀ hL_pos]
  have hM_pos : 0 < M_cap := by norm_num [M_cap]
  linarith [cert_M_cap, mul_lt_mul_of_pos_left hlL hM_pos]

set_option maxHeartbeats 400000 in
/-- **Proposition 7 (Improved affine minorant and `B < B1_val`):**
Under `initial_bounds`, `B_param K < B1_val`. -/
theorem improved_B_bound {K : Set (Rd 3)} (hKcomp : IsCompact K) (hKconv : Convex ℝ K)
    (hPK : P_tet ⊆ K) (hKS : K ⊆ S_tet) (hmin : minEnclosingVol K = 72)
    (hsup_v : ∀ i : Fin 4, supportFun K (vertP i) = 3)
    (hlL : l_val < L_param K) (hLR : L_param K ≤ R_val)
    (hBB0 : B_param K < B0_val) (hrR : (volume K).toReal / (8 / 3) ≤ R_val) :
    B_param K < B1_val := by
  have hLpos : 0 < L_param K := lt_trans (by norm_num [l_val]) hlL
  have hKne : K.Nonempty := ⟨0, hPK zero_mem_P_tet⟩
  have hlam_pos : 0 < eta_new + 2 * sigma_new - 1 := by
    change 0 < lam_new; rw [cert_lam_new_eq]; norm_num
  have hc_nn : 0 ≤ 2 * sigma_new - eta_new := by
    change 0 ≤ c_new; rw [cert_c_new_eq]; norm_num
  -- Apply `master_comparison` with `η = eta_new`, `σ = sigma_new`!
  have hmaster := master_comparison hKcomp hKconv hPK hLpos (η := eta_new) (σ := sigma_new)
    hc_nn hlam_pos ?_
  · -- If `B ≥ B1_val`, then `L * (lam_new * B1_val - c_new * L) ≤ r ≤ R_val`, contradicting convexity of `-f`!
    by_contra hge; push Not at hge
    have hquad_le : L_param K * (lam_new * B1_val - c_new * L_param K) ≤ R_val := by
      change L_param K * (lam_new * B_param K - c_new * L_param K) ≤ (volume K).toReal / (8 / 3) at hmaster
      have hmono : L_param K * (lam_new * B1_val - c_new * L_param K) ≤
          L_param K * (lam_new * B_param K - c_new * L_param K) := by
        have hlam_pos' : 0 < lam_new := by rw [cert_lam_new_eq]; norm_num
        nlinarith [mul_pos hLpos hlam_pos']
      linarith
    -- Concave quadratic on `[l_val, R_val]` is bounded below by `min (f l_val) (f R_val) > R_val`!
    have hc_pos : 0 < c_new := by rw [cert_c_new_eq]; norm_num
    have hRl : 0 < R_val - l_val := by norm_num [R_val, l_val]
    let t : ℝ := (L_param K - l_val) / (R_val - l_val)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hRl.le
    have ht1 : t ≤ 1 := (div_le_one hRl).mpr (by linarith)
    have hL_eq : L_param K = (1 - t) * l_val + t * R_val := by
      dsimp only [t]; field_simp [hRl.ne']; ring
    have hconc : (1 - t) * (l_val * (lam_new * B1_val - c_new * l_val)) +
        t * (R_val * (lam_new * B1_val - c_new * R_val)) ≤
        L_param K * (lam_new * B1_val - c_new * L_param K) := by
      rw [hL_eq]
      have hdiff : ((1 - t) * l_val + t * R_val) *
            (lam_new * B1_val - c_new * ((1 - t) * l_val + t * R_val)) -
          ((1 - t) * (l_val * (lam_new * B1_val - c_new * l_val)) +
            t * (R_val * (lam_new * B1_val - c_new * R_val))) =
          c_new * t * (1 - t) * (R_val - l_val) ^ 2 := by ring
      have hnn : 0 ≤ c_new * t * (1 - t) * (R_val - l_val) ^ 2 := by
        have : 0 ≤ 1 - t := by linarith
        positivity
      linarith
    have hgt : R_val < (1 - t) * (l_val * (lam_new * B1_val - c_new * l_val)) +
        t * (R_val * (lam_new * B1_val - c_new * R_val)) := by
      have h1 := cert_quad_l
      have h2 := cert_quad_R
      nlinarith
    linarith
  · -- Prove `eta_new + sigma_new * (θ - 2) ≤ h` for every normalized functional on `oppTet K`!
    intro v u c_off h hAI hv_hull h0 hw0 hw1 hmax hK_le
    let w : Fin 3 → ℝ := fun j => ⟪u, v j.succ⟫ + c_off
    let θ : ℝ := w 0 + w 1 + w 2
    change eta_new + sigma_new * (θ - 2) ≤ h
    have hKW : K ⊆ convexHull ℝ (Set.range v) := by
      rw [hv_hull]; intro x hx i; exact inner_le_supportFun hKcomp hx (-vertP i)
    have hρ_le : (volume (convexHull ℝ (Set.range v))).toReal / minEnclosingVol K ≤ kappa_new⁻¹ ^ 3 := by
      rw [hv_hull, oppTet_volume hLpos, hmin]
      have h1 : (L_param K) ^ 3 * (8 / 3) / 72 = (L_param K / 3) ^ 3 := by ring
      have h2 : kappa_new⁻¹ = R_val / 3 := by norm_num [kappa_new, R_val]
      rw [h1, h2]
      exact pow_le_pow_left₀ (by linarith) (div_le_div_of_nonneg_right hLR (by norm_num)) 3
    have hκ_pos : 0 < kappa_new := by norm_num [kappa_new, R_val]
    have hθ_ge1 : 1 ≤ θ := by
      have hs0 : (0 : Fin 3).succ = 1 := rfl
      have hs1 : (1 : Fin 3).succ = 2 := rfl
      have hs2 : (2 : Fin 3).succ = 3 := rfl
      have w0 := hw0 0; have w1 := hw0 1; have w2 := hw0 2
      simp only [hs0, hs1, hs2] at w0 w1 w2
      obtain ⟨j₀, hj₀⟩ := hmax
      match j₀ with
      | 0 => rw [hs0] at hj₀; dsimp only [θ, w]; simp only [hs0, hs1, hs2]; linarith
      | 1 => rw [hs1] at hj₀; dsimp only [θ, w]; simp only [hs0, hs1, hs2]; linarith
      | 2 => rw [hs2] at hj₀; dsimp only [θ, w]; simp only [hs0, hs1, hs2]; linarith
    have hθ_le3 : θ ≤ 3 := by
      have hs0 : (0 : Fin 3).succ = 1 := rfl
      have hs1 : (1 : Fin 3).succ = 2 := rfl
      have hs2 : (2 : Fin 3).succ = 3 := rfl
      have w0 := hw1 0; have w1 := hw1 1; have w2 := hw1 2
      simp only [hs0, hs1, hs2] at w0 w1 w2
      dsimp only [θ, w]; simp only [hs0, hs1, hs2]; linarith
    -- Helper: from `h + c₀ ≥ 0`, `c₀ ≥ 0`, and `kappa_new ^ 3 * ext_prod ≤ (h + c₀)^3`, deduce `bound ≤ h`.
    have hκ_ineq : ∀ c₀ : ℝ, 0 ≤ c₀ → 0 ≤ h + c₀ →
        kappa_new ^ 3 * ((w 0 + c₀) * (w 1 + c₀) * (w 2 + c₀)) ≤ (h + c₀) ^ 3 := fun c₀ hc₀ hhc₀ => by
      have hineq := intercept_ineq hAI hKW (by linarith) u c_off h c₀ h0 hw0 hK_le hc₀ hhc₀
      have hmul := mul_le_mul_of_nonneg_left hineq (pow_nonneg hκ_pos.le 3)
      have hκρ : kappa_new ^ 3 * ((volume (convexHull ℝ (Set.range v))).toReal / minEnclosingVol K) ≤ 1 := by
        calc kappa_new ^ 3 * ((volume (convexHull ℝ (Set.range v))).toReal / minEnclosingVol K)
            ≤ kappa_new ^ 3 * kappa_new⁻¹ ^ 3 := mul_le_mul_of_nonneg_left hρ_le (pow_nonneg hκ_pos.le 3)
          _ = 1 := by field_simp [hκ_pos.ne']
      nlinarith [pow_nonneg hhc₀ 3]
    -- Also note `0 ≤ h` since `K ⊆ conv(v)` is nonempty and `0 ≤ ⟪u, x⟫ + c_off` on `conv(v)`!
    have hh_nn : 0 ≤ h := by
      obtain ⟨x₀, hx₀⟩ := hKne
      have hge0 : 0 ≤ ⟪u, x₀⟫ + c_off := by
        have hxW := hKW hx₀
        have hsub : convexHull ℝ (Set.range v) ⊆ { y : Rd 3 | -c_off ≤ ⟪u, y⟫ } := by
          refine convexHull_min ?_ (convex_halfSpace_ge (innerSL ℝ u).isLinear _)
          rintro _ ⟨i, rfl⟩
          have hs0 : (0 : Fin 3).succ = 1 := rfl
          have hs1 : (1 : Fin 3).succ = 2 := rfl
          have hs2 : (2 : Fin 3).succ = 3 := rfl
          match i with
          | 0 => change -c_off ≤ ⟪u, v 0⟫; linarith
          | 1 => change -c_off ≤ ⟪u, v 1⟫; have := hw0 0; rw [hs0] at this; linarith
          | 2 => change -c_off ≤ ⟪u, v 2⟫; have := hw0 1; rw [hs1] at this; linarith
          | 3 => change -c_off ≤ ⟪u, v 3⟫; have := hw0 2; rw [hs2] at this; linarith
        have h1 : -c_off ≤ ⟪u, x₀⟫ := hsub hxW
        linarith
      exact hge0.trans (hK_le x₀ hx₀)
    rcases le_total θ 2 with hθ2 | hθ2
    · -- Case 1: `1 ≤ θ ≤ 2`: interpolate between `(θ = 1, c₀ = 1)` and `(θ = 2, c₀ = c0_new)`!
      let t : ℝ := θ - 1
      have ht0 : 0 ≤ t := by linarith
      have ht1 : t ≤ 1 := by linarith
      let c₀ : ℝ := (1 - t) * 1 + t * c0_new
      have hc₀_nn : 0 ≤ c₀ := by dsimp [c₀]; norm_num [c0_new]; nlinarith
      let L_val : ℝ := eta_new + sigma_new * (θ - 2)
      have hL_split : L_val + c₀ = (1 - t) * (1 + eta_new - sigma_new) + t * (eta_new + c0_new) := by
        dsimp [L_val, c₀, t]; ring
      have hinterp := geomMean3_concave_interp
        (a₁ := kappa_new * 2) (a₂ := kappa_new * 1) (a₃ := kappa_new * 1)
        (b₁ := kappa_new * (1 + c0_new)) (b₂ := kappa_new * (1 + c0_new)) (b₃ := kappa_new * c0_new)
        (A := 1 + eta_new - sigma_new) (B := eta_new + c0_new) (t := t)
        (by positivity) (by positivity) (by positivity)
        (by norm_num [kappa_new, R_val, c0_new]) (by norm_num [kappa_new, R_val, c0_new])
        (by norm_num [kappa_new, R_val, c0_new])
        cert_prop_new_theta1_pos.le (by norm_num [eta_new, c0_new])
        (by linarith [cert_prop_new_theta1,
          show (kappa_new * 2) * (kappa_new * 1) * (kappa_new * 1) = 2 * kappa_new ^ 3 by ring])
        (by linarith [cert_prop_new_theta2,
          show (kappa_new * (1 + c0_new)) * (kappa_new * (1 + c0_new)) * (kappa_new * c0_new) =
            kappa_new ^ 3 * c0_new * (1 + c0_new) ^ 2 by ring])
        ht0 ht1
      have hRHS_eq : ((1 - t) * (kappa_new * 2) + t * (kappa_new * (1 + c0_new))) *
          ((1 - t) * (kappa_new * 1) + t * (kappa_new * (1 + c0_new))) *
          ((1 - t) * (kappa_new * 1) + t * (kappa_new * c0_new)) =
          kappa_new ^ 3 * ((1 + c₀) * (θ - 1 + c₀) * c₀) := by
        dsimp [c₀, t]; ring
      rw [← hL_split, hRHS_eq] at hinterp
      have hprod := (prod_ge_extremal hw0 hw1 hmax hc₀_nn).1 hθ2
      have hineq := hκ_ineq c₀ hc₀_nn (by linarith)
      have hcube : (L_val + c₀) ^ 3 ≤ (h + c₀) ^ 3 :=
        hinterp.trans ((mul_le_mul_of_nonneg_left hprod (pow_nonneg hκ_pos.le 3)).trans hineq)
      by_contra hgt; push Not at hgt
      have hpow : (h + c₀) ^ 3 < (L_val + c₀) ^ 3 := pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
      linarith
    · rcases le_total θ (2 + z_new) with hθz | hθz
      · -- Case 2: `2 ≤ θ ≤ 2 + z_new`: interpolate between `(θ = 2, c₀ = c0_new)` and `(θ = 2 + z_new, c₀ = 0)`!
        have hz_pos : 0 < z_new := by norm_num [z_new]
        let t : ℝ := (θ - 2) / z_new
        have ht0 : 0 ≤ t := div_nonneg (by linarith) hz_pos.le
        have ht1 : t ≤ 1 := (div_le_one hz_pos).mpr (by linarith)
        let c₀ : ℝ := (1 - t) * c0_new
        have hc₀_nn : 0 ≤ c₀ := mul_nonneg (by linarith) (by norm_num [c0_new])
        let L_val : ℝ := eta_new + sigma_new * (θ - 2)
        have hL_split : L_val + c₀ = (1 - t) * (eta_new + c0_new) + t * h_star := by
          have h1 : sigma_new * (θ - 2) = t * (h_star - eta_new) := by
            dsimp [sigma_new, t]; field_simp [hz_pos.ne']
          dsimp [L_val, c₀]; linarith
        have hinterp := geomMean3_concave_interp
          (a₁ := kappa_new * (1 + c0_new)) (a₂ := kappa_new * (1 + c0_new)) (a₃ := kappa_new * c0_new)
          (b₁ := kappa_new * 1) (b₂ := kappa_new * 1) (b₃ := kappa_new * z_new)
          (A := eta_new + c0_new) (B := h_star) (t := t)
          (by norm_num [kappa_new, R_val, c0_new]) (by norm_num [kappa_new, R_val, c0_new])
          (by norm_num [kappa_new, R_val, c0_new])
          (by positivity) (by positivity) (by positivity)
          (by norm_num [eta_new, c0_new]) (by norm_num [h_star, M_cap, z_new])
          (by linarith [cert_prop_new_theta2,
            show (kappa_new * (1 + c0_new)) * (kappa_new * (1 + c0_new)) * (kappa_new * c0_new) =
              kappa_new ^ 3 * c0_new * (1 + c0_new) ^ 2 by ring])
          (by linarith [cert_prop_new_theta2z,
            show (kappa_new * 1) * (kappa_new * 1) * (kappa_new * z_new) = kappa_new ^ 3 * z_new by ring])
          ht0 ht1
        have hRHS_eq : ((1 - t) * (kappa_new * (1 + c0_new)) + t * (kappa_new * 1)) *
            ((1 - t) * (kappa_new * (1 + c0_new)) + t * (kappa_new * 1)) *
            ((1 - t) * (kappa_new * c0_new) + t * (kappa_new * z_new)) =
            kappa_new ^ 3 * ((1 + c₀) ^ 2 * (θ - 2 + c₀)) := by
          have h1 : t * z_new = θ - 2 := div_mul_cancel₀ _ hz_pos.ne'
          dsimp [c₀]; rw [show (1 - t) * (kappa_new * c0_new) + t * (kappa_new * z_new) =
            kappa_new * (θ - 2 + (1 - t) * c0_new) by rw [← h1]; ring]; ring
        rw [← hL_split, hRHS_eq] at hinterp
        have hprod := (prod_ge_extremal hw0 hw1 hmax hc₀_nn).2 hθ2
        have hineq := hκ_ineq c₀ hc₀_nn (by linarith)
        have hcube : (L_val + c₀) ^ 3 ≤ (h + c₀) ^ 3 :=
          hinterp.trans ((mul_le_mul_of_nonneg_left hprod (pow_nonneg hκ_pos.le 3)).trans hineq)
        by_contra hgt; push Not at hgt
        have hpow : (h + c₀) ^ 3 < (L_val + c₀) ^ 3 := pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
        linarith
      · -- Case 3: `2 + z_new ≤ θ ≤ 3`: use the barycentric cap (Lemma 6) on the contact point of the omitted facet!
        -- First identify `v k = t_opp K + L • vertP (π k)` for a permutation `π : Equiv.Perm (Fin 4)`.
        have hperm : ∃ π : Equiv.Perm (Fin 4), ∀ k : Fin 4, v k = t_opp K + L_param K • vertP (π k) := by
          have hv_sub : ∀ k : Fin 4, v k ∈ oppTet K := fun k => hv_hull ▸ subset_convexHull ℝ _ (Set.mem_range_self k)
          have hw_sub_v : ∀ i : Fin 4, ∃ k : Fin 4, v k = t_opp K + L_param K • vertP i := by
            intro i
            let wi := t_opp K + L_param K • vertP i
            have hwi_in : wi ∈ convexHull ℝ (Set.range v) := by
              rw [hv_hull, oppTet_eq_convexHull hLpos]
              exact subset_convexHull ℝ _ (Set.mem_range_self i)
            have hmax_wi : ∀ x ∈ oppTet K, ⟪vertP i, x⟫ ≤ ⟪vertP i, wi⟫ ∧
                (⟪vertP i, x⟫ = ⟪vertP i, wi⟫ → x = wi) := by
              intro x hx
              rw [oppTet_eq_vadd_smul hLpos] at hx
              rcases hx with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
              change ⟪vertP i, t_opp K + L_param K • p⟫ ≤ ⟪vertP i, t_opp K + L_param K • vertP i⟫ ∧ _
              rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, vertP_inner_self]
              have hp_le : ⟪vertP i, p⟫ ≤ 3 := by
                have := inner_le_supportFun P_tet_isHPolytope.isCompact hp (vertP i)
                rwa [P_tet_supportFun_vertP i] at this
              refine ⟨by nlinarith, fun heq => ?_⟩
              change ⟪vertP i, t_opp K + L_param K • p⟫ = ⟪vertP i, t_opp K⟫ + L_param K * 3 at heq
              rw [inner_add_right, inner_smul_right] at heq
              have hp3 : ⟪vertP i, p⟫ = 3 := by nlinarith
              have hp_eq : p = vertP i := by
                have hsum : ∑ j : Fin 4, ⟪-vertP j, p⟫ = 0 := by
                  rw [← sum_inner]
                  have : ∑ j : Fin 4, -vertP j = 0 := by rw [Finset.sum_neg_distrib, sum_vertP, neg_zero]
                  rw [this, inner_zero_left]
                have hsplit := Finset.add_sum_erase Finset.univ (fun j => ⟪-vertP j, p⟫) (Finset.mem_univ i)
                rw [inner_neg_left, hp3] at hsplit
                have hothers : ∀ j ∈ Finset.univ.erase i, ⟪-vertP j, p⟫ = 1 := by
                  intro j hj; by_contra hne
                  have hlt : ⟪-vertP j, p⟫ < 1 := lt_of_le_of_ne (hp j) hne
                  have hsum_lt : ∑ k ∈ Finset.univ.erase i, ⟪-vertP k, p⟫ < 3 := by
                    calc ∑ k ∈ Finset.univ.erase i, ⟪-vertP k, p⟫
                        < ∑ _k ∈ Finset.univ.erase i, (1 : ℝ) :=
                          Finset.sum_lt_sum (fun k _ => hp k) ⟨j, hj, hlt⟩
                      _ = 3 := by simp
                  linarith
                have hinner_v : ∀ j : Fin 4, ⟪vertP j, p⟫ =
                    match j with
                    | 0 => p 0 + p 1 + p 2
                    | 1 => p 0 - p 1 - p 2
                    | 2 => -p 0 + p 1 - p 2
                    | 3 => -p 0 - p 1 + p 2 := fun j => by
                  match j with
                  | 0 => simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three, vertP]
                  | 1 => simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three, vertP]; ring
                  | 2 => simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three, vertP]; ring
                  | 3 => simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three, vertP]; ring
                ext r
                match i with
                | 0 =>
                  have e0 := hp3; rw [hinner_v 0] at e0
                  have e1 := hothers 1 (by decide); rw [inner_neg_left, hinner_v 1] at e1
                  have e2 := hothers 2 (by decide); rw [inner_neg_left, hinner_v 2] at e2
                  have e3 := hothers 3 (by decide); rw [inner_neg_left, hinner_v 3] at e3
                  match r with
                  | 0 => change p 0 = (1 : ℝ); linarith
                  | 1 => change p 1 = (1 : ℝ); linarith
                  | 2 => change p 2 = (1 : ℝ); linarith
                | 1 =>
                  have e1 := hp3; rw [hinner_v 1] at e1
                  have e0 := hothers 0 (by decide); rw [inner_neg_left, hinner_v 0] at e0
                  have e2 := hothers 2 (by decide); rw [inner_neg_left, hinner_v 2] at e2
                  have e3 := hothers 3 (by decide); rw [inner_neg_left, hinner_v 3] at e3
                  match r with
                  | 0 => change p 0 = (1 : ℝ); linarith
                  | 1 => change p 1 = (-1 : ℝ); linarith
                  | 2 => change p 2 = (-1 : ℝ); linarith
                | 2 =>
                  have e2 := hp3; rw [hinner_v 2] at e2
                  have e0 := hothers 0 (by decide); rw [inner_neg_left, hinner_v 0] at e0
                  have e1 := hothers 1 (by decide); rw [inner_neg_left, hinner_v 1] at e1
                  have e3 := hothers 3 (by decide); rw [inner_neg_left, hinner_v 3] at e3
                  match r with
                  | 0 => change p 0 = (-1 : ℝ); linarith
                  | 1 => change p 1 = (1 : ℝ); linarith
                  | 2 => change p 2 = (-1 : ℝ); linarith
                | 3 =>
                  have e3 := hp3; rw [hinner_v 3] at e3
                  have e0 := hothers 0 (by decide); rw [inner_neg_left, hinner_v 0] at e0
                  have e1 := hothers 1 (by decide); rw [inner_neg_left, hinner_v 1] at e1
                  have e2 := hothers 2 (by decide); rw [inner_neg_left, hinner_v 2] at e2
                  match r with
                  | 0 => change p 0 = (-1 : ℝ); linarith
                  | 1 => change p 1 = (-1 : ℝ); linarith
                  | 2 => change p 2 = (1 : ℝ); linarith
              rw [hp_eq]; rfl
            have hex_k : ∃ k : Fin 4, ⟪vertP i, wi⟫ ≤ ⟪vertP i, v k⟫ := by
              by_contra hall; push Not at hall
              obtain ⟨k_max, _, hk_max⟩ := Finset.exists_max_image Finset.univ
                (fun k : Fin 4 => ⟪vertP i, v k⟫) Finset.univ_nonempty
              have hlt : ⟪vertP i, v k_max⟫ < ⟪vertP i, wi⟫ := hall k_max
              have hle_wi : ⟪vertP i, wi⟫ ≤ ⟪vertP i, v k_max⟫ :=
                (convexHull_min (by rintro _ ⟨k, rfl⟩; exact hk_max k (Finset.mem_univ k))
                  (convex_halfSpace_le (innerSL ℝ (vertP i)).isLinear _)) hwi_in
              linarith
            obtain ⟨k, hk⟩ := hex_k
            have ⟨hle, heq⟩ := hmax_wi (v k) (hv_sub k)
            exact ⟨k, heq (le_antisymm hle hk)⟩
          choose idx hidx using hw_sub_v
          have hidx_inj : Function.Injective idx := by
            intro i j hij
            have h1 : t_opp K + L_param K • vertP i = t_opp K + L_param K • vertP j := by
              rw [← hidx i, ← hidx j, hij]
            have h2 : vertP i = vertP j := smul_right_injective (Rd 3) hLpos.ne' (add_left_cancel h1)
            by_contra hne
            have := vertP_inner_ne hne; rw [h2, vertP_inner_self] at this; norm_num at this
          let e := Equiv.ofBijective idx ⟨hidx_inj, Finite.injective_iff_surjective.mp hidx_inj⟩
          refine ⟨e.symm, fun k => ?_⟩
          have := hidx (e.symm k)
          rw [show idx (e.symm k) = k from e.apply_symm_apply k] at this
          exact this
        obtain ⟨π, hπ⟩ := hperm
        -- Pick a contact point `x ∈ K` attaining `supportFun K (-vertP (π 0))`!
        obtain ⟨x, hxK, hx_att⟩ := supportFun_attained hKcomp hKne (-vertP (π 0))
        -- Write `x = ∑ k : Fin 4, y_k • v k` where `y_k = (baryP (π k) x + aParam K (π k)) / L_param K`!
        let y : Fin 4 → ℝ := fun k => (baryP (π k) x + aParam K (π k)) / L_param K
        have hy_sum : ∑ k : Fin 4, y k = 1 := by
          simp only [y, ← Finset.sum_div, Finset.sum_add_distrib]
          rw [Equiv.sum_comp π (fun i => baryP i x), Equiv.sum_comp π (fun i => aParam K i),
            sum_baryP, ← L_param_eq_one_add_sum_aParam, div_self hLpos.ne']
        have hy0 : y 0 = 0 := by
          dsimp only [y, baryP, aParam]
          rw [inner_neg_left] at hx_att
          have : 1 + ⟪vertP (π 0), x⟫ + (supportFun K (-vertP (π 0)) - 1) = 0 := by linarith
          have hnum : (1 + ⟪vertP (π 0), x⟫) / 4 + (supportFun K (-vertP (π 0)) - 1) / 4 = 0 := by linarith
          rw [hnum, zero_div]
        have hy_cap : ∀ j : Fin 3, y j.succ < M_cap := fun j =>
          barycentric_cap hKcomp hPK hKS hmin hsup_v hlL hBB0 (π j.succ) hxK
        have hx_comb : ∑ k : Fin 4, y k • v k = x := by
          have hsum_i : ∑ i : Fin 4, ((baryP i x + aParam K i) / L_param K) • (t_opp K + L_param K • vertP i) = x := by
            have h1 : ∀ i : Fin 4, ((baryP i x + aParam K i) / L_param K) • (t_opp K + L_param K • vertP i) =
                ((baryP i x + aParam K i) / L_param K) • t_opp K +
                (baryP i x) • vertP i + (aParam K i) • vertP i := fun i => by
              rw [smul_add, smul_smul, div_mul_cancel₀ _ hLpos.ne', add_smul, add_assoc]
            simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_smul]
            have htot : ∑ i : Fin 4, (baryP i x + aParam K i) / L_param K = 1 := by
              rw [← Finset.sum_div, Finset.sum_add_distrib, sum_baryP, ← L_param_eq_one_add_sum_aParam,
                div_self hLpos.ne']
            have hbx : ∑ i : Fin 4, baryP i x • vertP i = x := by
              have hbv : ∀ i : Fin 4, ⟪vertP i, x⟫ =
                  match i with
                  | 0 => x 0 + x 1 + x 2
                  | 1 => x 0 - x 1 - x 2
                  | 2 => -x 0 + x 1 - x 2
                  | 3 => -x 0 - x 1 + x 2 := fun i => by
                match i with
                | 0 => simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three, vertP]
                | 1 => simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three, vertP]; ring
                | 2 => simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three, vertP]; ring
                | 3 => simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three, vertP]; ring
              ext r
              simp only [Fin.sum_univ_four, baryP, hbv 0, hbv 1, hbv 2, hbv 3]
              match r with
              | 0 => simp [vertP]; ring
              | 1 => simp [vertP]; ring
              | 2 => simp [vertP]; ring
            have hax : t_opp K + ∑ i : Fin 4, aParam K i • vertP i = 0 := by
              ext r
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                Fin.sum_univ_four, t_opp, aParam, PiLp.neg_apply, PiLp.zero_apply]
              match r with
              | 0 => simp [vertP]; ring
              | 1 => simp [vertP]; ring
              | 2 => simp [vertP]; ring
            rw [htot, one_smul, hbx, add_right_comm, hax, zero_add]
          rw [← hsum_i]
          have hrew : ∑ k : Fin 4, y k • v k =
              ∑ k : Fin 4, ((baryP (π k) x + aParam K (π k)) / L_param K) • (t_opp K + L_param K • vertP (π k)) :=
            Finset.sum_congr rfl fun k _ => by rw [hπ k]
          rw [hrew]
          exact Equiv.sum_comp π (fun i => ((baryP i x + aParam K i) / L_param K) • (t_opp K + L_param K • vertP i))
        -- Evaluate `⟪u, x⟫ + c_off = ∑_{j : Fin 3} w j * y j.succ ≥ 1 - M_cap * (3 - θ)`!
        have hval_x : ⟪u, x⟫ + c_off = w 0 * y 1 + w 1 * y 2 + w 2 * y 3 := by
          have hs2 : (2 : Fin 3).succ = 3 := rfl
          rw [← hx_comb, inner_sum]
          simp only [inner_smul_right, Fin.sum_univ_four, hy0, zero_mul, zero_add]
          rw [Fin.sum_univ_four, hy0, zero_add] at hy_sum
          dsimp only [w]
          simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hs2]
          have : c_off = (y 1 + y 2 + y 3) * c_off := by rw [hy_sum, one_mul]
          linarith
        have hcap_bound : 1 - M_cap * (3 - θ) ≤ h := by
          have hle := hK_le x hxK
          rw [hval_x] at hle
          rw [Fin.sum_univ_four, hy0, zero_add] at hy_sum
          have h1 : 1 - (w 0 * y 1 + w 1 * y 2 + w 2 * y 3) =
              (1 - w 0) * y 1 + (1 - w 1) * y 2 + (1 - w 2) * y 3 := by linarith
          have h2 : (1 - w 0) * y 1 + (1 - w 1) * y 2 + (1 - w 2) * y 3 ≤ M_cap * (3 - θ) := by
            have hs0 : (0 : Fin 3).succ = 1 := rfl
            have hs1 : (1 : Fin 3).succ = 2 := rfl
            have hs2 : (2 : Fin 3).succ = 3 := rfl
            have h0' : 0 ≤ 1 - w 0 := by linarith [hw1 0]
            have h1' : 0 ≤ 1 - w 1 := by linarith [hw1 1]
            have h2' : 0 ≤ 1 - w 2 := by linarith [hw1 2]
            have hc0 := (hy_cap 0).le; have hc1 := (hy_cap 1).le; have hc2 := (hy_cap 2).le
            rw [hs0] at hc0; rw [hs1] at hc1; rw [hs2] at hc2
            dsimp only [θ]
            nlinarith
          linarith
        -- Compare `eta_new + sigma_new * (θ - 2)` with `1 - M_cap * (3 - θ)` for `θ ≥ 2 + z_new`!
        have hslope := cert_sigma_lt_M
        have hmatch : eta_new + sigma_new * z_new = 1 - M_cap * (1 - z_new) := by
          dsimp only [sigma_new, h_star]
          have hz_ne : z_new ≠ 0 := by norm_num [z_new]
          field_simp [hz_ne]; ring
        have hdiff : (1 - M_cap * (3 - θ)) - (eta_new + sigma_new * (θ - 2)) =
            (M_cap - sigma_new) * (θ - (2 + z_new)) := by linarith
        nlinarith

/-! ### Section 7: Averaging four near-minimal stars and Theorem 1 -/

/-- Vertices of the template tetrahedron `U_i` (`β = 1/10`). -/
def uVert (i : Fin 4) : Fin 4 → Rd 3
  | 0 => 0
  | 1 => -(vertP i 0) • EuclideanSpace.single 0 (1 : ℝ) - (1 / 10 : ℝ) • vertP i
  | 2 => -(vertP i 1) • EuclideanSpace.single 1 (1 : ℝ) - (1 / 10 : ℝ) • vertP i
  | 3 => -(vertP i 2) • EuclideanSpace.single 2 (1 : ℝ) - (1 / 10 : ℝ) • vertP i

private lemma uVert_succ_apply (i : Fin 4) (c r : Fin 3) :
    uVert i c.succ r = -(vertP i c) * (if r = c then 1 else 0) - (1 / 10 : ℝ) * vertP i r := by
  match c with
  | 0 =>
    change uVert i 1 r = _
    simp [uVert, EuclideanSpace.single, PiLp.single_apply]; split_ifs <;> ring
  | 1 =>
    change uVert i 2 r = _
    simp [uVert, EuclideanSpace.single, PiLp.single_apply]; split_ifs <;> ring
  | 2 =>
    change uVert i 3 r = _
    simp [uVert, EuclideanSpace.single, PiLp.single_apply]; split_ifs <;> ring

/-- The template tetrahedron `U_i = conv(uVert i)`. -/
def U_template (i : Fin 4) : Set (Rd 3) :=
  convexHull ℝ (Set.range (uVert i))

/-- The centroid of `U_i`: `g_i = -(13/40) • vertP i`. -/
def g_template (i : Fin 4) : Rd 3 :=
  -(13 / 40 : ℝ) • vertP i

lemma sum_g_template : ∑ i : Fin 4, g_template i = 0 := by
  simp only [g_template, ← Finset.smul_sum, sum_vertP, smul_zero]

lemma g_template_eq_avg (i : Fin 4) :
    g_template i = (1 / 4 : ℝ) • ∑ k : Fin 4, uVert i k := by
  ext r; fin_cases i <;> fin_cases r <;>
  · simp [g_template, Fin.sum_univ_four, uVert, vertP]; norm_num

lemma g_template_mem_U_template (i : Fin 4) : g_template i ∈ U_template i := by
  rw [g_template_eq_avg, U_template]
  have hcm : (1 / 4 : ℝ) • ∑ k : Fin 4, uVert i k =
      Finset.univ.centerMass (fun _ : Fin 4 => (1 / 4 : ℝ)) (uVert i) := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ (by simp), Finset.smul_sum]
  rw [hcm]
  exact Finset.centerMass_mem_convexHull _ (fun _ _ => by norm_num) (by norm_num)
    (fun k _ => Set.mem_range_self k)

private lemma starNormal_inner_uVert (i : Fin 4) (r : Fin 4) (c : Fin 3) :
    ⟪starNormal (1 / 13) i r, uVert i c.succ⟫ =
      if r = c.castSucc then 1 else if r = 3 then -1 else 0 := by
  fin_cases i <;> fin_cases r <;> fin_cases c <;>
  · simp [starNormal, uVert, vertP, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num

/-- Explicit vertices of the `α = 1/13` tilted star `T_i`: `v_i(k) = x0_i - H_i • uVert i k`. -/
def starVert (K : Set (Rd 3)) (i : Fin 4) (k : Fin 4) : Rd 3 :=
  (∑ c : Fin 3, starOffset (1 / 13) K i c.castSucc • uVert i c.succ) -
    starH (1 / 13) K i • uVert i k

/-- Centroid of `starTet (1/13) K i`. -/
def starCentroid (K : Set (Rd 3)) (i : Fin 4) : Rd 3 :=
  (∑ c : Fin 3, starOffset (1 / 13) K i c.castSucc • uVert i c.succ) -
    starH (1 / 13) K i • g_template i

lemma starTet_eq_convexHull_starVert {K : Set (Rd 3)} {i : Fin 4}
    (hHpos : 0 < starH (1 / 13) K i) :
    AffineIndependent ℝ (starVert K i) ∧
    starTet (1 / 13) K i = convexHull ℝ (Set.range (starVert K i)) := by
  let x0 := ∑ c : Fin 3, starOffset (1 / 13) K i c.castSucc • uVert i c.succ
  let H := starH (1 / 13) K i
  have hdet : (tetEdgeMatrix (starVert K i)).det = (starH (1 / 13) K i) ^ 3 * (13 / 10) := by
    have hs2 : (2 : Fin 3).succ = 3 := rfl
    rw [Matrix.det_fin_three]
    simp only [tetEdgeMatrix, Matrix.of_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hs2]
    match i with
    | 0 =>
      simp only [starVert, uVert, vertP, PiLp.sub_apply, PiLp.smul_apply, smul_zero, sub_zero,
        sub_sub_cancel_left, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Fin.reduceEq, ↓reduceIte]
      ring
    | 1 =>
      simp only [starVert, uVert, vertP, PiLp.sub_apply, PiLp.smul_apply, smul_zero, sub_zero,
        sub_sub_cancel_left, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Fin.reduceEq, ↓reduceIte]
      ring
    | 2 =>
      simp only [starVert, uVert, vertP, PiLp.sub_apply, PiLp.smul_apply, smul_zero, sub_zero,
        sub_sub_cancel_left, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Fin.reduceEq, ↓reduceIte]
      ring
    | 3 =>
      simp only [starVert, uVert, vertP, PiLp.sub_apply, PiLp.smul_apply, smul_zero, sub_zero,
        sub_sub_cancel_left, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Fin.reduceEq, ↓reduceIte]
      ring
  have hAI : AffineIndependent ℝ (starVert K i) := by
    rw [affineIndependent_iff_tetEdgeMatrix_det_ne_zero, hdet]
    exact mul_ne_zero (pow_ne_zero 3 hHpos.ne') (by norm_num)
  refine ⟨hAI, ?_⟩
  ext x; constructor
  · intro hx
    -- Slack coordinates `s_c = (h_{ic} - ⟪n_{ic}, x⟫) / H ≥ 0` sum to `≤ 1` and give `x = x0 - H ∑ s_c uVert i c.succ`!
    let s : Fin 3 → ℝ := fun c => (starOffset (1 / 13) K i c.castSucc - ⟪starNormal (1 / 13) i c.castSucc, x⟫) / H
    have hs0 : ∀ c : Fin 3, 0 ≤ s c := fun c => div_nonneg (sub_nonneg.mpr (hx c.castSucc)) hHpos.le
    have hssum : s 0 + s 1 + s 2 ≤ 1 := by
      have h3 := hx 3
      have hsn : starNormal (1 / 13) i 3 = -(starNormal (1 / 13) i 0 + starNormal (1 / 13) i 1 + starNormal (1 / 13) i 2) := by
        have := sum_starNormal (1 / 13) i
        rw [Fin.sum_univ_four] at this
        exact eq_neg_of_add_eq_zero_right (by simpa [add_assoc] using this)
      rw [hsn, inner_neg_left, inner_add_left, inner_add_left] at h3
      have hH_eq : H = starOffset (1 / 13) K i 0 + starOffset (1 / 13) K i 1 +
          starOffset (1 / 13) K i 2 + starOffset (1 / 13) K i 3 := by
        simp [H, starH, Fin.sum_univ_four, add_assoc]
      have hc0 : (0 : Fin 3).castSucc = 0 := rfl
      have hc1 : (1 : Fin 3).castSucc = 1 := rfl
      have hc2 : (2 : Fin 3).castSucc = 2 := rfl
      simp only [s, hc0, hc1, hc2]
      have hnum : (starOffset (1 / 13) K i 0 - ⟪starNormal (1 / 13) i 0, x⟫) +
          (starOffset (1 / 13) K i 1 - ⟪starNormal (1 / 13) i 1, x⟫) +
          (starOffset (1 / 13) K i 2 - ⟪starNormal (1 / 13) i 2, x⟫) ≤ H := by linarith
      have : (starOffset (1 / 13) K i 0 - ⟪starNormal (1 / 13) i 0, x⟫) / H +
          (starOffset (1 / 13) K i 1 - ⟪starNormal (1 / 13) i 1, x⟫) / H +
          (starOffset (1 / 13) K i 2 - ⟪starNormal (1 / 13) i 2, x⟫) / H =
          ((starOffset (1 / 13) K i 0 - ⟪starNormal (1 / 13) i 0, x⟫) +
          (starOffset (1 / 13) K i 1 - ⟪starNormal (1 / 13) i 1, x⟫) +
          (starOffset (1 / 13) K i 2 - ⟪starNormal (1 / 13) i 2, x⟫)) / H := by ring
      rw [this, div_le_one hHpos]; exact hnum
    let w : Fin 4 → ℝ := ![1 - s 0 - s 1 - s 2, s 0, s 1, s 2]
    have hw1 : ∑ k : Fin 4, w k = 1 := by simp [Fin.sum_univ_four, w]; ring
    have hx_eq : ∑ k : Fin 4, w k • starVert K i k = x := by
      -- Check equality by taking inner products with the 3 linearly independent normals `starNormal (1/13) i r`!
      have hinner_eq : ∀ r : Fin 3, ⟪starNormal (1 / 13) i r.castSucc, ∑ k : Fin 4, w k • starVert K i k⟫ =
          ⟪starNormal (1 / 13) i r.castSucc, x⟫ := by
        intro r
        have hcomb : ∑ k : Fin 4, w k • starVert K i k =
            x0 - H • (s 0 • uVert i 1 + s 1 • uVert i 2 + s 2 • uVert i 3) := by
          have hw0' : w 0 = 1 - s 0 - s 1 - s 2 := rfl
          have hw1' : w 1 = s 0 := rfl
          have hw2' : w 2 = s 1 := rfl
          have hw3' : w 3 = s 2 := rfl
          have hu0 : uVert i 0 = 0 := rfl
          rw [Fin.sum_univ_four, hw0', hw1', hw2', hw3']
          simp only [starVert, hu0, smul_zero, sub_zero]
          dsimp only [x0, H]
          module
        rw [hcomb, inner_sub_right, inner_smul_right, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_right, inner_smul_right]
        have hx0_r : ⟪starNormal (1 / 13) i r.castSucc, x0⟫ = starOffset (1 / 13) K i r.castSucc := by
          dsimp only [x0]; rw [inner_sum]
          simp_rw [inner_smul_right, starNormal_inner_uVert]
          fin_cases r <;> simp [Fin.sum_univ_three]
        rw [hx0_r]
        have hs0 : (0 : Fin 3).succ = 1 := rfl
        have hs1 : (1 : Fin 3).succ = 2 := rfl
        have hs2 : (2 : Fin 3).succ = 3 := rfl
        have hc0 : (0 : Fin 3).castSucc = 0 := rfl
        have hc1 : (1 : Fin 3).castSucc = 1 := rfl
        have hc2 : (2 : Fin 3).castSucc = 2 := rfl
        have hHne : H ≠ 0 := hHpos.ne'
        match r with
        | 0 =>
          have h0 := starNormal_inner_uVert i 0 0
          have h1 := starNormal_inner_uVert i 0 1
          have h2 := starNormal_inner_uVert i 0 2
          rw [hs0] at h0; rw [hs1] at h1; rw [hs2] at h2
          simp only [hc0, hc1, hc2, Fin.reduceEq, ↓reduceIte] at h0 h1 h2
          rw [hc0, h0, h1, h2]
          dsimp only [s]; rw [hc0]; field_simp [hHne]; ring
        | 1 =>
          have h0 := starNormal_inner_uVert i 1 0
          have h1 := starNormal_inner_uVert i 1 1
          have h2 := starNormal_inner_uVert i 1 2
          rw [hs0] at h0; rw [hs1] at h1; rw [hs2] at h2
          simp only [hc0, hc1, hc2, Fin.reduceEq, ↓reduceIte] at h0 h1 h2
          rw [hc1, h0, h1, h2]
          dsimp only [s]; rw [hc1]; field_simp [hHne]; ring
        | 2 =>
          have h0 := starNormal_inner_uVert i 2 0
          have h1 := starNormal_inner_uVert i 2 1
          have h2 := starNormal_inner_uVert i 2 2
          rw [hs0] at h0; rw [hs1] at h1; rw [hs2] at h2
          simp only [hc0, hc1, hc2, Fin.reduceEq, ↓reduceIte] at h0 h1 h2
          rw [hc2, h0, h1, h2]
          dsimp only [s]; rw [hc2]; field_simp [hHne]; ring
      -- Since `det(starNormal (1/13) i 0,1,2) = -10/13 ≠ 0`, equal inner products imply equal vectors!
      have hdet_ne : (Matrix.of fun r c : Fin 3 => starNormal (1 / 13) i r.castSucc c).det ≠ 0 := by
        rw [starNormal_det]; norm_num
      let N_mat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r c => starNormal (1 / 13) i r.castSucc c
      let e3 : Rd 3 ≃ₗ[ℝ] (Fin 3 → ℝ) := (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv
      let N : Rd 3 →ₗ[ℝ] Rd 3 := e3.symm.toLinearMap.comp ((Matrix.toLin' N_mat).comp e3.toLinearMap)
      have hinj : Function.Injective N := linearMap_injective_of_det_ne_zero (by
        rw [show N.det = N_mat.det from by
          have hconj : N.det = (Matrix.toLin' N_mat).det := by
            simpa [N] using LinearMap.det_conj (Matrix.toLin' N_mat) e3.symm
          rw [hconj, LinearMap.det_toLin']]
        exact hdet_ne)
      apply hinj
      ext r
      have hNr : ∀ z : Rd 3, (N z) r = ⟪starNormal (1 / 13) i r.castSucc, z⟫ := fun z => by
        change (Matrix.mulVec N_mat z.ofLp) r = _
        simp only [Matrix.mulVec, dotProduct, N_mat, Matrix.of_apply, PiLp.inner_apply,
          RCLike.inner_apply, RCLike.conj_to_real]
        refine Finset.sum_congr rfl fun c _ => mul_comm _ _
      rw [hNr, hNr, hinner_eq r]
    rw [← hx_eq, ← Finset.centerMass_eq_of_sum_1 Finset.univ (starVert K i) hw1]
    exact Finset.centerMass_mem_convexHull _
      (fun k _ => by fin_cases k <;> simp [w] <;> linarith [hs0 0, hs0 1, hs0 2])
      (by linarith) (fun k _ => Set.mem_range_self k)
  · intro hx
    have hsub : convexHull ℝ (Set.range (starVert K i)) ⊆ starTet (1 / 13) K i := by
      refine convexHull_min ?_ (fun y₁ hy₁ y₂ hy₂ a b ha hb hab j => by
        change ⟪starNormal (1 / 13) i j, a • y₁ + b • y₂⟫ ≤ starOffset (1 / 13) K i j
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        calc a * ⟪starNormal (1 / 13) i j, y₁⟫ + b * ⟪starNormal (1 / 13) i j, y₂⟫
            ≤ a * starOffset (1 / 13) K i j + b * starOffset (1 / 13) K i j :=
              add_le_add (mul_le_mul_of_nonneg_left (hy₁ j) ha) (mul_le_mul_of_nonneg_left (hy₂ j) hb)
          _ = starOffset (1 / 13) K i j := by rw [← add_mul, hab, one_mul])
      rintro _ ⟨k, rfl⟩ r
      change ⟪starNormal (1 / 13) i r, x0 - H • uVert i k⟫ ≤ starOffset (1 / 13) K i r
      rw [inner_sub_right, inner_smul_right]
      have hx0_r : ⟪starNormal (1 / 13) i r, x0⟫ =
          if r = 3 then starOffset (1 / 13) K i 3 - H else starOffset (1 / 13) K i r := by
        dsimp only [x0]; rw [inner_sum]
        simp_rw [inner_smul_right, starNormal_inner_uVert]
        match r with
        | 0 => simp [Fin.sum_univ_three]
        | 1 => simp [Fin.sum_univ_three]
        | 2 => simp [Fin.sum_univ_three]
        | 3 => simp [Fin.sum_univ_three, H, starH, Fin.sum_univ_four]; ring
      rw [hx0_r]
      have hs0 : (0 : Fin 3).succ = 1 := rfl
      have hs1 : (1 : Fin 3).succ = 2 := rfl
      have hs2 : (2 : Fin 3).succ = 3 := rfl
      match k with
      | 0 =>
        simp only [uVert, inner_zero_right, mul_zero, sub_zero]
        split_ifs with hr
        · subst hr; linarith
        · linarith
      | 1 =>
        have h := starNormal_inner_uVert i r 0; rw [hs0] at h; rw [h]
        match r with
        | 0 => simp; linarith
        | 1 => simp
        | 2 => simp
        | 3 => simp
      | 2 =>
        have h := starNormal_inner_uVert i r 1; rw [hs1] at h; rw [h]
        match r with
        | 0 => simp
        | 1 => simp; linarith
        | 2 => simp
        | 3 => simp
      | 3 =>
        have h := starNormal_inner_uVert i r 2; rw [hs2] at h; rw [h]
        match r with
        | 0 => simp
        | 1 => simp
        | 2 => simp; linarith
        | 3 => simp
    exact hsub hx

lemma starTet_diff_eq {K : Set (Rd 3)} {i : Fin 4} (hHpos : 0 < starH (1 / 13) K i) :
    starTet (1 / 13) K i + (-starTet (1 / 13) K i) =
      starH (1 / 13) K i • (U_template i + (-U_template i)) := by
  let x0 := ∑ c : Fin 3, starOffset (1 / 13) K i c.castSucc • uVert i c.succ
  let H := starH (1 / 13) K i
  have hT_eq : starTet (1 / 13) K i = x0 +ᵥ ((-H) • U_template i) := by
    rw [(starTet_eq_convexHull_starVert hHpos).2, U_template]
    have hnegH : -H ≠ 0 := neg_ne_zero.mpr hHpos.ne'
    let Slin : Rd 3 ≃ₗ[ℝ] Rd 3 :=
      { toFun := fun v => (-H) • v
        map_add' := fun v w => smul_add (-H) v w
        map_smul' := fun c v => by rw [smul_smul, mul_comm, ← smul_smul]; rfl
        invFun := fun v => (-H)⁻¹ • v
        left_inv := fun v => by dsimp only; rw [smul_smul, inv_mul_cancel₀ hnegH, one_smul]
        right_inv := fun v => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hnegH, one_smul] }
    let A : Rd 3 ≃ᵃ[ℝ] Rd 3 := Slin.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ x0)
    have h1 : x0 +ᵥ ((-H) • convexHull ℝ (Set.range (uVert i))) =
        A '' convexHull ℝ (Set.range (uVert i)) := by
      ext y; constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨u, hu, by change (-H) • u + x0 = x0 + (-H) • u; abel⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨(-H) • u, ⟨u, hu, rfl⟩, by change x0 + (-H) • u = (-H) • u + x0; abel⟩
    rw [h1, ← AffineEquiv.coe_toAffineMap, AffineMap.image_convexHull, ← Set.range_comp]
    congr 2; ext k; simp [A, Slin, starVert, x0, H, vadd_eq_add, sub_eq_add_neg, add_comm]
  rw [hT_eq]
  ext y; constructor
  · rintro ⟨_, ⟨_, ⟨u₁, hu₁, rfl⟩, rfl⟩, w, hw, rfl⟩
    rcases hw with ⟨_, ⟨u₂, hu₂, rfl⟩, hw_eq⟩
    have hw' : w = -(x0 + (-H) • u₂) := neg_eq_iff_eq_neg.mp hw_eq.symm
    rw [hw']
    refine ⟨u₂ + (-u₁), Set.add_mem_add hu₂ (show -(-u₁) ∈ U_template i by simpa using hu₁), ?_⟩
    change H • (u₂ + -u₁) = (x0 + (-H) • u₁) + -(x0 + (-H) • u₂)
    module
  · rintro ⟨_, ⟨u₂, hu₂, w, hw, rfl⟩, rfl⟩
    let u₁ := -w
    have hu₁ : u₁ ∈ U_template i := hw
    have hw' : w = -u₁ := (neg_neg w).symm
    rw [hw']
    refine ⟨x0 +ᵥ ((-H) • u₁), ⟨(-H) • u₁, ⟨u₁, hu₁, rfl⟩, rfl⟩,
      -(x0 +ᵥ ((-H) • u₂)),
      show -(-(x0 +ᵥ ((-H) • u₂))) ∈ x0 +ᵥ ((-H) • U_template i) by
        rw [neg_neg]; exact ⟨(-H) • u₂, ⟨u₂, hu₂, rfl⟩, rfl⟩, ?_⟩
    change (x0 + (-H) • u₁) + -(x0 + (-H) • u₂) = H • (u₂ + -u₁)
    module

lemma starCentroidTet_eq {K : Set (Rd 3)} {i : Fin 4} (hHpos : 0 < starH (1 / 13) K i) :
    convexHull ℝ (Set.range fun k : Fin 4 => (1 / 3 : ℝ) • ∑ j ∈ Finset.univ.erase k, starVert K i j) =
      starCentroid K i +ᵥ ((starH (1 / 13) K i / 3) • ((-g_template i) +ᵥ U_template i)) := by
  let H := starH (1 / 13) K i
  have hH3 : H / 3 ≠ 0 := by positivity
  let Slin : Rd 3 ≃ₗ[ℝ] Rd 3 :=
    { toFun := fun v => (H / 3) • v
      map_add' := fun v w => smul_add (H / 3) v w
      map_smul' := fun c v => by rw [smul_smul, mul_comm, ← smul_smul]; rfl
      invFun := fun v => (H / 3)⁻¹ • v
      left_inv := fun v => by dsimp only; rw [smul_smul, inv_mul_cancel₀ hH3, one_smul]
      right_inv := fun v => by dsimp only; rw [smul_smul, mul_inv_cancel₀ hH3, one_smul] }
  let A : Rd 3 ≃ᵃ[ℝ] Rd 3 :=
    (AffineEquiv.vaddConst ℝ (-g_template i)).trans
      (Slin.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ (starCentroid K i)))
  have h1 : starCentroid K i +ᵥ ((H / 3) • ((-g_template i) +ᵥ U_template i)) =
      A '' U_template i := by
    ext y; simp [A, Slin, Set.mem_vadd_set, Set.mem_smul_set, vadd_eq_add, add_comm]
  rw [h1, U_template, ← AffineEquiv.coe_toAffineMap, AffineMap.image_convexHull, ← Set.range_comp]
  refine congrArg (convexHull ℝ) (congrArg Set.range (funext fun k => ?_))
  have havg := g_template_eq_avg i
  have hsplit := Finset.add_sum_erase Finset.univ (fun j => uVert i j) (Finset.mem_univ k)
  have hsum_u : ∑ j ∈ Finset.univ.erase k, uVert i j = (4 : ℝ) • g_template i - uVert i k := by
    have h4g : (4 : ℝ) • g_template i = ∑ j : Fin 4, uVert i j := by
      rw [havg, smul_smul]; norm_num
    rw [h4g, ← hsplit]; abel
  have hsum_v : ∑ j ∈ Finset.univ.erase k, starVert K i j =
      (3 : ℝ) • (∑ c : Fin 3, starOffset (1 / 13) K i c.castSucc • uVert i c.succ) -
        H • ((4 : ℝ) • g_template i - uVert i k) := by
    simp only [starVert, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
      ← Finset.smul_sum, hsum_u]
    rw [show (4 - 1 : ℕ) • (∑ c : Fin 3, starOffset (1 / 13) K i c.castSucc • uVert i c.succ) =
      (3 : ℝ) • (∑ c : Fin 3, starOffset (1 / 13) K i c.castSucc • uVert i c.succ) from by
        rw [show (4 - 1 : ℕ) = 3 by rfl, ← Nat.cast_smul_eq_nsmul ℝ 3]; norm_num]
  rw [hsum_v]
  change (1 / 3 : ℝ) • ((3 : ℝ) • (∑ c : Fin 3, starOffset (1 / 13) K i c.castSucc • uVert i c.succ) -
      H • ((4 : ℝ) • g_template i - uVert i k)) =
    (H / 3) • (uVert i k + -g_template i) + starCentroid K i
  dsimp only [starCentroid, H]
  module

/-- **Lemma 8 (Minkowski template inclusions, eq. 20 of `report.tex`):**
1. `(1/4) • P_tet + (5/4) • (-P_tet) ⊆ U_0 + U_1 + U_2 + U_3`.
2. `U_i + (-U_i) ⊆ (11/20) • D_body` for every `i : Fin 4`. -/
theorem template_inclusions :
    ((1 / 4 : ℝ) • P_tet + (5 / 4 : ℝ) • (-P_tet) ⊆
      U_template 0 + U_template 1 + U_template 2 + U_template 3) ∧
    (∀ i : Fin 4, U_template i + (-U_template i) ⊆ (11 / 20 : ℝ) • D_body) := by
  let U_sum := U_template 0 + U_template 1 + U_template 2 + U_template 3
  have hU_conv : Convex ℝ U_sum :=
    (((convex_convexHull ℝ _).add (convex_convexHull ℝ _)).add (convex_convexHull ℝ _)).add
      (convex_convexHull ℝ _)
  have h0U : (0 : Rd 3) ∈ U_sum := by
    have h0i : ∀ i : Fin 4, (0 : Rd 3) ∈ U_template i := fun i =>
      subset_convexHull ℝ _ ⟨0, rfl⟩
    have : (0 : Rd 3) = 0 + 0 + 0 + 0 := by simp
    rw [this]; exact Set.add_mem_add (Set.add_mem_add (Set.add_mem_add (h0i 0) (h0i 1)) (h0i 2)) (h0i 3)
  -- Part 1: verify `(1/4) • vertP 0 - (5/4) • vertP 1 ∈ U_sum`, then apply tetrahedral symmetries!
  have hbase : (1 / 4 : ℝ) • vertP 0 - (5 / 4 : ℝ) • vertP 1 ∈ U_sum := by
    let p₀ : Rd 3 := uVert 0 1
    let p₁ : Rd 3 := (1 / 2 : ℝ) • uVert 1 2 + (1 / 2 : ℝ) • uVert 1 3
    let p₂ : Rd 3 := uVert 2 3
    let p₃ : Rd 3 := uVert 3 2
    have hp₀ : p₀ ∈ U_template 0 := subset_convexHull ℝ _ (Set.mem_range_self 1)
    have hp₁ : p₁ ∈ U_template 1 := (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (Set.mem_range_self 2))
      (subset_convexHull ℝ _ (Set.mem_range_self 3))
      (by norm_num) (by norm_num) (by norm_num)
    have hp₂ : p₂ ∈ U_template 2 := subset_convexHull ℝ _ (Set.mem_range_self 3)
    have hp₃ : p₃ ∈ U_template 3 := subset_convexHull ℝ _ (Set.mem_range_self 2)
    have hsum : p₀ + p₁ + p₂ + p₃ = (1 / 4 : ℝ) • vertP 0 - (5 / 4 : ℝ) • vertP 1 := by
      ext r; fin_cases r <;>
      · simp [p₀, p₁, p₂, p₃, uVert, vertP]; norm_num
    rw [← hsum]
    exact Set.add_mem_add (Set.add_mem_add (Set.add_mem_add hp₀ hp₁) hp₂) hp₃
  -- Build a helper for linear maps that permute `{U_template 0, U_template 1, U_template 2, U_template 3}`!
  have hsym : ∀ (T : Rd 3 →ₗ[ℝ] Rd 3) (π : Equiv.Perm (Fin 4)),
      (∀ i : Fin 4, ∀ k : Fin 4, ∃ l : Fin 4, T (uVert i k) = uVert (π i) l) →
      ∀ x ∈ U_sum, T x ∈ U_sum := by
    intro T π hTu x hx
    have hTU : ∀ i : Fin 4, ∀ y ∈ U_template i, T y ∈ U_template (π i) := fun i y hy => by
      have hsub : T '' U_template i ⊆ U_template (π i) := by
        rw [U_template, LinearMap.image_convexHull]
        refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
        obtain ⟨l, hl⟩ := hTu i k
        rw [hl]; exact subset_convexHull ℝ _ (Set.mem_range_self l)
      exact hsub ⟨y, hy, rfl⟩
    rcases hx with ⟨_, ⟨_, ⟨a0, ha0, a1, ha1, rfl⟩, a2, ha2, rfl⟩, a3, ha3, rfl⟩
    rw [map_add, map_add, map_add]
    let f : Fin 4 → Rd 3 := ![T a0, T a1, T a2, T a3]
    have hf : ∀ i : Fin 4, f i ∈ U_template (π i) := fun i => by
      fin_cases i
      · exact hTU 0 a0 ha0
      · exact hTU 1 a1 ha1
      · exact hTU 2 a2 ha2
      · exact hTU 3 a3 ha3
    have hsum_eq : T a0 + T a1 + T a2 + T a3 =
        f (π.symm 0) + f (π.symm 1) + f (π.symm 2) + f (π.symm 3) := by
      have h1 : ∑ i : Fin 4, f i = ∑ j : Fin 4, f (π.symm j) := (Equiv.sum_comp π.symm f).symm
      have hf0 : f 0 = T a0 := rfl
      have hf1 : f 1 = T a1 := rfl
      have hf2 : f 2 = T a2 := rfl
      have hf3 : f 3 = T a3 := rfl
      rw [Fin.sum_univ_four, Fin.sum_univ_four, hf0, hf1, hf2, hf3] at h1
      exact h1
    rw [hsum_eq]
    have hmem : ∀ j : Fin 4, f (π.symm j) ∈ U_template j := fun j => by
      have := hf (π.symm j); simpa using this
    exact Set.add_mem_add (Set.add_mem_add (Set.add_mem_add (hmem 0) (hmem 1)) (hmem 2)) (hmem 3)
  -- Coordinate permutations and even sign changes preserve `U_sum`!
  have hperm_U : ∀ (σ : Equiv.Perm (Fin 3)) (π : Equiv.Perm (Fin 4)),
      (∀ i : Fin 4, ∀ r : Fin 3, vertP i (σ r) = vertP (π i) r) →
      ∀ x ∈ U_sum, (WithLp.toLp 2 (fun r : Fin 3 => x (σ r)) : Rd 3) ∈ U_sum := by
    intro σ π hσ x hx
    let T : Rd 3 →ₗ[ℝ] Rd 3 :=
      { toFun := fun z => WithLp.toLp 2 (fun r => z (σ r))
        map_add' := fun _ _ => by ext r; rfl
        map_smul' := fun _ _ => by ext r; rfl }
    refine hsym T π (fun i k => ?_) x hx
    have hsucc_step : ∀ c : Fin 3, T (uVert i c.succ) = uVert (π i) (σ.symm c).succ := fun c => by
      ext r
      change uVert i c.succ (σ r) = uVert (π i) (σ.symm c).succ r
      rw [uVert_succ_apply, uVert_succ_apply, hσ i r]
      have hc : vertP i c = vertP (π i) (σ.symm c) := by
        have := hσ i (σ.symm c); simpa using this
      simp only [hc, Equiv.apply_eq_iff_eq_symm_apply]
    match k with
    | 0 => exact ⟨0, by ext r; simp [T, uVert]⟩
    | 1 => exact ⟨(σ.symm 0).succ, hsucc_step 0⟩
    | 2 => exact ⟨(σ.symm 1).succ, hsucc_step 1⟩
    | 3 => exact ⟨(σ.symm 2).succ, hsucc_step 2⟩
  -- Even sign changes `s_a r = vertP a r` preserve `U_sum`!
  have hsign_U : ∀ (a : Fin 4), ∀ x ∈ U_sum,
      (WithLp.toLp 2 (fun r : Fin 3 => vertP a r * x r) : Rd 3) ∈ U_sum := by
    intro a x hx
    let T : Rd 3 →ₗ[ℝ] Rd 3 :=
      { toFun := fun z => WithLp.toLp 2 (fun r => vertP a r * z r)
        map_add' := fun z₁ z₂ => by
          ext r; change vertP a r * (z₁ r + z₂ r) = vertP a r * z₁ r + vertP a r * z₂ r; ring
        map_smul' := fun c z => by
          ext r; change vertP a r * (c * z r) = c * (vertP a r * z r); ring }
    let π : Equiv.Perm (Fin 4) :=
      match a with
      | 0 => 1
      | 1 => Equiv.swap 0 1 * Equiv.swap 2 3
      | 2 => Equiv.swap 0 2 * Equiv.swap 1 3
      | 3 => Equiv.swap 0 3 * Equiv.swap 1 2
    have hvert : ∀ (i : Fin 4) (r : Fin 3), vertP a r * vertP i r = vertP (π i) r := fun i r => by
      fin_cases a <;> fin_cases i <;> fin_cases r <;>
        simp [π, vertP, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    refine hsym T π (fun i k => ⟨k, ?_⟩) x hx
    ext r
    change vertP a r * uVert i k r = uVert (π i) k r
    match k with
    | 0 => simp [uVert]
    | 1 =>
      change vertP a r * uVert i (0 : Fin 3).succ r = uVert (π i) (0 : Fin 3).succ r
      rw [uVert_succ_apply, uVert_succ_apply, mul_sub, ← hvert i r]
      by_cases hr : r = 0
      · subst hr; rw [if_pos rfl, ← hvert i 0]; ring
      · rw [if_neg hr]; ring
    | 2 =>
      change vertP a r * uVert i (1 : Fin 3).succ r = uVert (π i) (1 : Fin 3).succ r
      rw [uVert_succ_apply, uVert_succ_apply, mul_sub, ← hvert i r]
      by_cases hr : r = 1
      · subst hr; rw [if_pos rfl, ← hvert i 1]; ring
      · rw [if_neg hr]; ring
    | 3 =>
      change vertP a r * uVert i (2 : Fin 3).succ r = uVert (π i) (2 : Fin 3).succ r
      rw [uVert_succ_apply, uVert_succ_apply, mul_sub, ← hvert i r]
      by_cases hr : r = 2
      · subst hr; rw [if_pos rfl, ← hvert i 2]; ring
      · rw [if_neg hr]; ring
  -- Now prove `(1/4) • vertP i - (5/4) • vertP j ∈ U_sum` for all `i ≠ j`!
  have hall_ne : ∀ i j : Fin 4, i ≠ j → (1 / 4 : ℝ) • vertP i - (5 / 4 : ℝ) • vertP j ∈ U_sum := by
    -- First get `(0, 1), (0, 2), (0, 3)` by coordinate permutations fixing `vertP 0 = (1,1,1)`!
    have h01 : (1 / 4 : ℝ) • vertP 0 - (5 / 4 : ℝ) • vertP 1 ∈ U_sum := hbase
    have h02 : (1 / 4 : ℝ) • vertP 0 - (5 / 4 : ℝ) • vertP 2 ∈ U_sum := by
      have h := hperm_U (Equiv.swap 0 1) (Equiv.swap 1 2)
        (fun i r => by fin_cases i <;> fin_cases r <;> simp [vertP, Equiv.swap_apply_def]) _ h01
      convert h using 1; ext r; fin_cases r <;> simp [vertP, Equiv.swap_apply_def]
    have h03 : (1 / 4 : ℝ) • vertP 0 - (5 / 4 : ℝ) • vertP 3 ∈ U_sum := by
      have h := hperm_U (Equiv.swap 0 2) (Equiv.swap 1 3)
        (fun i r => by fin_cases i <;> fin_cases r <;> simp [vertP, Equiv.swap_apply_def]) _ h01
      convert h using 1; ext r; fin_cases r <;> simp [vertP, Equiv.swap_apply_def]
    -- Now apply the 4 even sign changes `hsign_U a` to map `0` to any `i : Fin 4`!
    intro i j hij
    fin_cases i
    · fin_cases j
      · exact absurd rfl hij
      · exact h01
      · exact h02
      · exact h03
    · fin_cases j
      · have h := hsign_U 1 _ h01; convert h using 1; ext r; fin_cases r <;> simp [vertP] <;> ring
      · exact absurd rfl hij
      · have h := hsign_U 1 _ h03; convert h using 1; ext r; fin_cases r <;> simp [vertP] <;> ring
      · have h := hsign_U 1 _ h02; convert h using 1; ext r; fin_cases r <;> simp [vertP] <;> ring
    · fin_cases j
      · have h := hsign_U 2 _ h02; convert h using 1; ext r; fin_cases r <;> simp [vertP] <;> ring
      · have h := hsign_U 2 _ h03; convert h using 1; ext r; fin_cases r <;> simp [vertP] <;> ring
      · exact absurd rfl hij
      · have h := hsign_U 2 _ h01; convert h using 1; ext r; fin_cases r <;> simp [vertP] <;> ring
    · fin_cases j
      · have h := hsign_U 3 _ h03; convert h using 1; ext r; fin_cases r <;> simp [vertP] <;> ring
      · have h := hsign_U 3 _ h02; convert h using 1; ext r; fin_cases r <;> simp [vertP] <;> ring
      · have h := hsign_U 3 _ h01; convert h using 1; ext r; fin_cases r <;> simp [vertP] <;> ring
      · exact absurd rfl hij
  -- For `i = j`: `(1/4) • vertP i - (5/4) • vertP i = -vertP i` is `(3/4) • avg_{j ≠ i} (v_j/4 - 5 v_i/4) + (1/4) • 0 ∈ U_sum`!
  have hall : ∀ i j : Fin 4, (1 / 4 : ℝ) • vertP i + (5 / 4 : ℝ) • (-vertP j) ∈ U_sum := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have havg : (1 / 3 : ℝ) • ∑ k ∈ Finset.univ.erase i, ((1 / 4 : ℝ) • vertP k - (5 / 4 : ℝ) • vertP i) ∈ U_sum := by
        have hcm : (1 / 3 : ℝ) • ∑ k ∈ Finset.univ.erase i, ((1 / 4 : ℝ) • vertP k - (5 / 4 : ℝ) • vertP i) =
            (Finset.univ.erase i).centerMass (fun _ => (1 / 3 : ℝ))
              (fun k => (1 / 4 : ℝ) • vertP k - (5 / 4 : ℝ) • vertP i) := by
          rw [Finset.centerMass_eq_of_sum_1 _ _ (by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]),
            Finset.smul_sum]
        rw [hcm]
        exact hU_conv.centerMass_mem (fun _ _ => by norm_num)
          (by simp [Finset.card_erase_of_mem (Finset.mem_univ i)])
          (fun k hk => hall_ne k i (Finset.ne_of_mem_erase hk))
      have havg_eq : (1 / 3 : ℝ) • ∑ k ∈ Finset.univ.erase i, ((1 / 4 : ℝ) • vertP k - (5 / 4 : ℝ) • vertP i) =
          -(4 / 3 : ℝ) • vertP i := by
        have hsplit := Finset.add_sum_erase Finset.univ vertP (Finset.mem_univ i)
        rw [sum_vertP] at hsplit
        have hneg : ∑ k ∈ Finset.univ.erase i, vertP k = -vertP i := eq_neg_of_add_eq_zero_right hsplit
        rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hneg, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        module
      rw [havg_eq] at havg
      have hmem := hU_conv havg h0U (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
      have heq : (3 / 4 : ℝ) • (-(4 / 3 : ℝ) • vertP i) + (1 / 4 : ℝ) • (0 : Rd 3) =
          (1 / 4 : ℝ) • vertP i + (5 / 4 : ℝ) • (-vertP i) := by module
      rwa [← heq]
    · have := hall_ne i j hij
      rwa [sub_eq_add_neg, ← smul_neg] at this
  refine ⟨?_, ?_⟩
  · -- By convexity of `U_sum`, `(1/4) • P_tet + (5/4) • (-P_tet) ⊆ U_sum`!
    rintro _ ⟨_, ⟨p, hp, rfl⟩, _, ⟨q', hq', rfl⟩, rfl⟩
    let q := -q'
    have hq : q ∈ P_tet := hq'
    rw [(neg_neg q').symm]
    -- Fix `q`, vary `p ∈ P_tet = conv(vertP)`; for each `vertP i`, vary `q ∈ P_tet = conv(vertP)`.
    have hq_step : ∀ i : Fin 4, (1 / 4 : ℝ) • vertP i + (5 / 4 : ℝ) • (-q) ∈ U_sum := by
      intro i
      have hsub : P_tet ⊆ { z : Rd 3 | (1 / 4 : ℝ) • vertP i + (5 / 4 : ℝ) • (-z) ∈ U_sum } := by
        rw [P_tet_eq_convexHull]
        refine convexHull_min (by rintro _ ⟨j, rfl⟩; exact hall i j) ?_
        intro z₁ hz₁ z₂ hz₂ a b ha hb hab
        change (1 / 4 : ℝ) • vertP i + (5 / 4 : ℝ) • (-(a • z₁ + b • z₂)) ∈ U_sum
        have heq : (1 / 4 : ℝ) • vertP i + (5 / 4 : ℝ) • (-(a • z₁ + b • z₂)) =
            a • ((1 / 4 : ℝ) • vertP i + (5 / 4 : ℝ) • (-z₁)) +
            b • ((1 / 4 : ℝ) • vertP i + (5 / 4 : ℝ) • (-z₂)) := by
          have : (1 / 4 : ℝ) • vertP i = a • ((1 / 4 : ℝ) • vertP i) + b • ((1 / 4 : ℝ) • vertP i) := by
            rw [← add_smul, hab, one_smul]
          conv_lhs => rw [this]
          module
        rw [heq]; exact hU_conv hz₁ hz₂ ha hb hab
      exact hsub hq
    have hp_step : P_tet ⊆ { z : Rd 3 | (1 / 4 : ℝ) • z + (5 / 4 : ℝ) • (-q) ∈ U_sum } := by
      rw [P_tet_eq_convexHull]
      refine convexHull_min (by rintro _ ⟨i, rfl⟩; exact hq_step i) ?_
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      change (1 / 4 : ℝ) • (a • z₁ + b • z₂) + (5 / 4 : ℝ) • (-q) ∈ U_sum
      have heq : (1 / 4 : ℝ) • (a • z₁ + b • z₂) + (5 / 4 : ℝ) • (-q) =
          a • ((1 / 4 : ℝ) • z₁ + (5 / 4 : ℝ) • (-q)) +
          b • ((1 / 4 : ℝ) • z₂ + (5 / 4 : ℝ) • (-q)) := by
        have : (5 / 4 : ℝ) • (-q) = a • ((5 / 4 : ℝ) • (-q)) + b • ((5 / 4 : ℝ) • (-q)) := by
          rw [← add_smul, hab, one_smul]
        conv_lhs => rw [this]
        module
      rw [heq]; exact hU_conv hz₁ hz₂ ha hb hab
    exact hp_step hp
  · -- Part 2: `U_template i + (-U_template i) ⊆ (11/20) • D_body` via `D_body_eq_setOf`!
    intro i
    have hD_conv : Convex ℝ ((11 / 20 : ℝ) • D_body) :=
      (P_tet_isHPolytope.convex.add P_tet_isHPolytope.convex.neg).smul _
    have hmem_11_20 : ∀ x : Rd 3,
        (∀ r : Fin 3, |x r| ≤ 11 / 10) → |x 0| + |x 1| + |x 2| ≤ 22 / 10 →
        x ∈ (11 / 20 : ℝ) • D_body := by
      intro x hinf hl1
      refine ⟨(20 / 11 : ℝ) • x, ?_, by
        change (11 / 20 : ℝ) • ((20 / 11 : ℝ) • x) = x; rw [smul_smul]; norm_num⟩
      rw [D_body_eq_setOf]
      refine ⟨fun r => ?_, ?_⟩
      · change |(20 / 11 : ℝ) * x r| ≤ 2
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20 / 11)]
        linarith [hinf r]
      · change |(20 / 11 : ℝ) * x 0| + |(20 / 11 : ℝ) * x 1| + |(20 / 11 : ℝ) * x 2| ≤ 4
        simp_rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20 / 11)]
        linarith
    have hverts : ∀ a b : Fin 4, uVert i a + (-uVert i b) ∈ (11 / 20 : ℝ) • D_body := by
      have habs_v : ∀ r : Fin 3, |vertP i r| = 1 := fun r => by
        fin_cases i <;> fin_cases r <;> simp [vertP]
      have hv0 : ∀ r : Fin 3, vertP 0 r = 1 := fun r => by fin_cases r <;> simp [vertP]
      have hu_scale : ∀ (k : Fin 4) (r : Fin 3), uVert i k r = vertP i r * uVert 0 k r := fun k r => by
        have hstep : ∀ c : Fin 3, uVert i c.succ r = vertP i r * uVert 0 c.succ r := fun c => by
          rw [uVert_succ_apply, uVert_succ_apply, hv0 c, hv0 r]
          by_cases hr : r = c
          · subst hr; rw [if_pos rfl]; ring
          · rw [if_neg hr]; ring
        match k with
        | 0 => simp [uVert]
        | 1 => exact hstep 0
        | 2 => exact hstep 1
        | 3 => exact hstep 2
      have habs_diff : ∀ (a b : Fin 4) (r : Fin 3),
          |(uVert i a + -uVert i b) r| = |(uVert 0 a + -uVert 0 b) r| := fun a b r => by
        change |uVert i a r + -uVert i b r| = |uVert 0 a r + -uVert 0 b r|
        rw [hu_scale a r, hu_scale b r, ← mul_neg, ← mul_add, abs_mul, habs_v r, one_mul]
      intro a b
      refine hmem_11_20 _ (fun r => ?_) ?_
      · rw [habs_diff a b r]
        fin_cases a <;> fin_cases b <;> fin_cases r <;> simp [uVert, vertP] <;> norm_num
      · rw [habs_diff a b 0, habs_diff a b 1, habs_diff a b 2]
        fin_cases a <;> fin_cases b <;> simp [uVert, vertP] <;> norm_num
    rintro _ ⟨p, hp, q', hq', rfl⟩
    let q := -q'
    have hq : q ∈ U_template i := hq'
    have hq'eq : q' = -q := (neg_neg q').symm
    rw [hq'eq]
    have hq_step : ∀ a : Fin 4, uVert i a + (-q) ∈ (11 / 20 : ℝ) • D_body := fun a => by
      have hsub : U_template i ⊆ { z : Rd 3 | uVert i a + (-z) ∈ (11 / 20 : ℝ) • D_body } := by
        rw [U_template]
        refine convexHull_min (by rintro _ ⟨b, rfl⟩; exact hverts a b) ?_
        intro z₁ hz₁ z₂ hz₂ s t hs ht hst
        change uVert i a + (-(s • z₁ + t • z₂)) ∈ (11 / 20 : ℝ) • D_body
        have heq : uVert i a + (-(s • z₁ + t • z₂)) =
            s • (uVert i a + (-z₁)) + t • (uVert i a + (-z₂)) := by
          have : uVert i a = s • uVert i a + t • uVert i a := by rw [← add_smul, hst, one_smul]
          conv_lhs => rw [this]
          module
        rw [heq]; exact hD_conv hz₁ hz₂ hs ht hst
      exact hsub hq
    have hp_step : U_template i ⊆ { z : Rd 3 | z + (-q) ∈ (11 / 20 : ℝ) • D_body } := by
      rw [U_template]
      refine convexHull_min (by rintro _ ⟨a, rfl⟩; exact hq_step a) ?_
      intro z₁ hz₁ z₂ hz₂ s t hs ht hst
      change (s • z₁ + t • z₂) + (-q) ∈ (11 / 20 : ℝ) • D_body
      have heq : (s • z₁ + t • z₂) + (-q) = s • (z₁ + (-q)) + t • (z₂ + (-q)) := by
        have : -q = s • (-q) + t • (-q) := by rw [← add_smul, hst, one_smul]
        conv_lhs => rw [this]
        module
      rw [heq]; exact hD_conv hz₁ hz₂ hs ht hst
    exact hp_step hp

set_option maxHeartbeats 400000 in
/-- **Theorem 1 (`thm:main` of `report.tex`):**
For every 3D compact convex body `K ⊆ ℝ³` with nonempty interior,
`0 < minEnclosingVol K` and `minEnclosingVol K < (27000 / 3071) * (volume K).toReal`. -/
theorem enclosing_tetrahedron_bound {K : Set (Rd 3)}
    (hKcomp : IsCompact K) (hKconv : Convex ℝ K) (hKint : (interior K).Nonempty) :
    0 < minEnclosingVol K ∧ minEnclosingVol K < (27000 / 3071 : ℝ) * (volume K).toReal := by
  have ⟨_, _, _, _, hmin_pos⟩ := exists_min_enclosing_tetrahedron hKcomp hKint
  refine ⟨hmin_pos, ?_⟩
  obtain ⟨K', hK'comp, hK'conv, hPK', hK'S, hminK', hratio, hsup_v, h3L, hLr⟩ :=
    exists_normalized_body hKcomp hKconv hKint
  have hKvol_pos : 0 < (volume K).toReal := by
    obtain ⟨c, hc⟩ := hKint
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
    exact ENNReal.toReal_pos
      ((Metric.measure_ball_pos volume c hr).trans_le (measure_mono (hb.trans interior_subset))).ne'
      hKcomp.measure_lt_top.ne
  have hK'vol_pos : 0 < (volume K').toReal := by
    have hPpos : 0 < (volume P_tet).toReal := by rw [volume_P_tet]; norm_num
    have hle : (volume P_tet).toReal ≤ (volume K').toReal :=
      ENNReal.toReal_mono hK'comp.measure_lt_top.ne (measure_mono hPK')
    linarith
  -- Equivalently, prove `R_val < r := (volume K').toReal / (8/3)` by contradiction!
  suffices hR_lt_r : R_val < (volume K').toReal / (8 / 3) by
    rw [← div_lt_iff₀ hKvol_pos, hratio]
    have h27 : (27000 / 3071 : ℝ) = 27 / R_val := by norm_num [R_val]
    rw [h27]
    exact div_lt_div_of_pos_left (by norm_num) (by norm_num [R_val]) hR_lt_r
  by_contra hrR; push Not at hrR
  have ⟨hlL, hLR, hbB, hBB0⟩ := initial_bounds hK'comp hK'conv hPK' hminK' hsup_v h3L hLr hrR
  have hBB1 : B_param K' < B1_val :=
    improved_B_bound hK'comp hK'conv hPK' hK'S hminK' hsup_v hlL hLR hBB0 hrR
  -- Section 7: analyze the four `α = 1/13` tilted stars `T_i`!
  let H : Fin 4 → ℝ := fun i => starH (1 / 13) K' i
  let Hstar : ℝ := Hstar_cubed ^ (1 / 3 : ℝ)
  have hHstar_pos : 0 < Hstar := Real.rpow_pos_of_pos (by norm_num [Hstar_cubed]) _
  have hHstar3 : Hstar ^ 3 = Hstar_cubed := by
    dsimp [Hstar]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num [Hstar_cubed])]; norm_num
  have hh0_lt_Hstar : h0_floor < Hstar := by
    by_contra hge; push Not at hge
    have hpow : Hstar ^ 3 ≤ h0_floor ^ 3 := pow_le_pow_left₀ hHstar_pos.le hge 3
    rw [hHstar3] at hpow; linarith [cert_h0_floor]
  have hstar_props : ∀ i : Fin 4, Hstar ≤ H i ∧ 0 < H i := fun i => by
    have ⟨_, _, hHpos, _, hcube⟩ := starTet_props hK'comp hPK' hminK' (α := 1 / 13) (by norm_num) (by norm_num) i
    refine ⟨?_, hHpos⟩
    have hcube' : Hstar ^ 3 ≤ (H i) ^ 3 := by rw [hHstar3]; dsimp [H, Hstar_cubed]; linarith
    by_contra hlt; push Not at hlt
    have hpow : (H i) ^ 3 < Hstar ^ 3 := pow_lt_pow_left₀ hlt hHpos.le (by norm_num)
    linarith
  have havg_H : (1 / 4 : ℝ) * ∑ i : Fin 4, H i < Hbar_val := by
    have havg := star_avg_bound hK'comp ⟨0, hPK' zero_mem_P_tet⟩ hsup_v (α := 1 / 13) (by norm_num) (by norm_num)
    have hfn : (1 - 2 * (1 / 13 : ℝ)) * B_param K' + 3 - 9 * (1 / 13 : ℝ) +
        3 * (1 / 13 : ℝ) * L_param K' = Hbar_fn (B_param K') (L_param K') := by
      dsimp [Hbar_fn]; ring
    rw [hfn] at havg
    have hlt : Hbar_fn (B_param K') (L_param K') < Hbar_val := by
      dsimp [Hbar_val, Hbar_fn]; linarith
    exact havg.trans_lt hlt
  have hH_le_max : ∀ i : Fin 4, H i ≤ H_max_val := fun i => by
    have hsplit := Finset.add_sum_erase Finset.univ H (Finset.mem_univ i)
    have hothers : 3 * h0_floor ≤ ∑ j ∈ Finset.univ.erase i, H j := by
      have hcard : (Finset.univ.erase i).card = 3 := by simp
      calc 3 * h0_floor = ∑ _j ∈ Finset.univ.erase i, h0_floor := by simp [Finset.sum_const, hcard]
        _ ≤ ∑ j ∈ Finset.univ.erase i, H j := Finset.sum_le_sum fun j _ => hh0_lt_Hstar.le.trans (hstar_props j).1
    dsimp only [H_max_val, Delta_val]
    linarith
  -- For each `i`, `ρ_i = (H i / Hstar)^3 ≤ x_ratio^3 < C_fun (1/20)`, so `∃ e_i ∈ [0, 1/20)` with `C_fun e_i = ρ_i`.
  have he_ex : ∀ i : Fin 4, ∃ e : ℝ, 0 ≤ e ∧ e < 1 / 20 ∧
      C_fun e = (H i / Hstar) ^ 3 ∧ e ^ 2 ≤ (80 / 513 : ℝ) * ((H i / Hstar) ^ 3 - 1) := by
    intro i
    have hHi_ge : Hstar ≤ H i := (hstar_props i).1
    have hρ1 : 1 ≤ (H i / Hstar) ^ 3 := one_le_pow₀ ((one_le_div hHstar_pos).mpr hHi_ge)
    have hrat_le : H i / Hstar ≤ x_ratio := by
      dsimp only [x_ratio]
      calc H i / Hstar ≤ H_max_val / Hstar := div_le_div_of_nonneg_right (hH_le_max i) hHstar_pos.le
        _ ≤ H_max_val / h0_floor := div_le_div_of_nonneg_left (by rw [cert_H_max_eq]; norm_num)
            (by norm_num [h0_floor]) hh0_lt_Hstar.le
    have hρ_lt_C : (H i / Hstar) ^ 3 < C_fun (1 / 20) :=
      (pow_le_pow_left₀ (div_nonneg (hstar_props i).2.le hHstar_pos.le) hrat_le 3).trans_lt cert_x_cubed_lt_C
    have hρ_lt_32 : (H i / Hstar) ^ 3 < 32 / 27 :=
      hρ_lt_C.trans (by norm_num [C_fun])
    obtain ⟨e, ⟨⟨he0, he1⟩, hCe⟩, _⟩ := exists_unique_e_of_rho hρ1 hρ_lt_32
    have he_lt20 : e < 1 / 20 := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hlt
      · linarith
      · have := C_fun_strictMonoOn ⟨by norm_num, by norm_num⟩ ⟨he0, he1.le⟩ hlt
        linarith
    have he2_le : e ^ 2 ≤ (80 / 513 : ℝ) * ((H i / Hstar) ^ 3 - 1) := by
      have hden_pos : 0 < (1 + 3 * e) * (2 - 3 * e) ^ 2 := C_denom_pos he0 he1.le
      have h1 : 1 - ((H i / Hstar) ^ 3)⁻¹ = (27 / 4 : ℝ) * e ^ 2 * (1 - e) := by
        rw [← hCe, C_fun, inv_div, C_denom_expand]; ring
      have h2 : 1 - ((H i / Hstar) ^ 3)⁻¹ ≤ (H i / Hstar) ^ 3 - 1 := by
        let ρ := (H i / Hstar) ^ 3
        have hpos : 0 < ρ := by dsimp [ρ]; linarith
        have hmul : (ρ - 1) - (1 - ρ⁻¹) = (ρ - 1) ^ 2 / ρ := by field_simp [hpos.ne']
        have hnn : 0 ≤ (ρ - 1) ^ 2 / ρ := by positivity
        change 1 - ρ⁻¹ ≤ ρ - 1
        linarith
      have h3 : (19 / 20 : ℝ) ≤ 1 - e := by linarith
      nlinarith [sq_nonneg e]
    exact ⟨e, he0, he_lt20, hCe, he2_le⟩
  choose es hes0 hes20 hesC hes2 using he_ex
  -- Bound `δ_act = (11/20) * (1/4) * ∑_i es i * H i ≤ delta_bound` via Cauchy–Schwarz!
  let δ_act : ℝ := (11 / 20 : ℝ) * ((1 / 4 : ℝ) * ∑ i : Fin 4, es i * H i)
  have hδ_nn : 0 ≤ δ_act := by
    dsimp only [δ_act]
    exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ => mul_nonneg (hes0 i) (hstar_props i).2.le))
  have hδ_le : δ_act ≤ delta_bound := by
    -- First bound `(1/4) ∑_i ((H i / Hstar)^3 - 1) ≤ mu_val`!
    -- For each `i`, `1 ≤ H i / Hstar ≤ x_ratio`, so `(H i / Hstar)^3 - 1 ≤ (1 + x_ratio + x_ratio^2) * (H i / Hstar - 1)`!
    have hsum_rho : (1 / 4 : ℝ) * ∑ i : Fin 4, ((H i / Hstar) ^ 3 - 1) ≤ mu_val := by
      have hterm : ∀ i : Fin 4, (H i / Hstar) ^ 3 - 1 ≤
          (1 + x_ratio + x_ratio ^ 2) * (H i / Hstar - 1) := fun i => by
        have hge1 : 1 ≤ H i / Hstar := (one_le_div hHstar_pos).mpr (hstar_props i).1
        have hle_x : H i / Hstar ≤ x_ratio := by
          dsimp only [x_ratio]
          calc H i / Hstar ≤ H_max_val / Hstar := div_le_div_of_nonneg_right (hH_le_max i) hHstar_pos.le
            _ ≤ H_max_val / h0_floor := div_le_div_of_nonneg_left (by rw [cert_H_max_eq]; norm_num)
                (by norm_num [h0_floor]) hh0_lt_Hstar.le
        have hfac : (H i / Hstar) ^ 3 - 1 =
            (1 + (H i / Hstar) + (H i / Hstar) ^ 2) * (H i / Hstar - 1) := by ring
        rw [hfac]
        have hsq : (H i / Hstar) ^ 2 ≤ x_ratio ^ 2 :=
          pow_le_pow_left₀ (by linarith) hle_x 2
        nlinarith
      calc (1 / 4 : ℝ) * ∑ i : Fin 4, ((H i / Hstar) ^ 3 - 1)
          ≤ (1 / 4 : ℝ) * ∑ i : Fin 4, (1 + x_ratio + x_ratio ^ 2) * (H i / Hstar - 1) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (by norm_num)
        _ = (1 + x_ratio + x_ratio ^ 2) * (((1 / 4 : ℝ) * ∑ i : Fin 4, H i) / Hstar - 1) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
        _ ≤ (1 + x_ratio + x_ratio ^ 2) * (Delta_val / h0_floor) := by
            have h1 : ((1 / 4 : ℝ) * ∑ i : Fin 4, H i) / Hstar - 1 ≤ Delta_val / h0_floor := by
              have hnum : (1 / 4 : ℝ) * ∑ i : Fin 4, H i - Hstar ≤ Delta_val := by
                dsimp only [Delta_val]; linarith
              have hdiv1 : ((1 / 4 : ℝ) * ∑ i : Fin 4, H i) / Hstar - 1 =
                  ((1 / 4 : ℝ) * ∑ i : Fin 4, H i - Hstar) / Hstar := by field_simp [hHstar_pos.ne']
              rw [hdiv1]
              calc ((1 / 4 : ℝ) * ∑ i : Fin 4, H i - Hstar) / Hstar
                  ≤ Delta_val / Hstar := div_le_div_of_nonneg_right hnum hHstar_pos.le
                _ ≤ Delta_val / h0_floor := div_le_div_of_nonneg_left cert_Delta_pos.le
                    (by norm_num [h0_floor]) hh0_lt_Hstar.le
            have hx_nn : 0 ≤ 1 + x_ratio + x_ratio ^ 2 := by
              have : 0 ≤ x_ratio := by rw [x_ratio, cert_H_max_eq]; norm_num [h0_floor]
              positivity
            exact mul_le_mul_of_nonneg_left h1 hx_nn
    -- By Cauchy–Schwarz (`(∑ e_i H_i)^2 ≤ (∑ e_i^2) (∑ H_i^2)`), and `H_i ≤ H_max_val` so `(1/4) ∑ H_i^2 ≤ H_max_val^2`!
    have hcs : ((1 / 4 : ℝ) * ∑ i : Fin 4, es i * H i) ^ 2 ≤
        ((1 / 4 : ℝ) * ∑ i : Fin 4, (es i) ^ 2) * ((1 / 4 : ℝ) * ∑ i : Fin 4, (H i) ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4)) es H
      nlinarith
    have hsum_e2 : (1 / 4 : ℝ) * ∑ i : Fin 4, (es i) ^ 2 ≤ (80 / 513 : ℝ) * mu_val := by
      calc (1 / 4 : ℝ) * ∑ i : Fin 4, (es i) ^ 2
          ≤ (1 / 4 : ℝ) * ∑ i : Fin 4, (80 / 513 : ℝ) * ((H i / Hstar) ^ 3 - 1) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hes2 i) (by norm_num)
        _ = (80 / 513 : ℝ) * ((1 / 4 : ℝ) * ∑ i : Fin 4, ((H i / Hstar) ^ 3 - 1)) := by
            rw [← Finset.mul_sum]; ring
        _ ≤ (80 / 513 : ℝ) * mu_val := mul_le_mul_of_nonneg_left hsum_rho (by norm_num)
    have hsum_H2 : (1 / 4 : ℝ) * ∑ i : Fin 4, (H i) ^ 2 ≤ H_max_val ^ 2 := by
      have h1 : ∑ i : Fin 4, (H i) ^ 2 ≤ ∑ _i : Fin 4, H_max_val ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hstar_props i).2.le (hH_le_max i) 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] at h1
      linarith
    have hδ_sq : δ_act ^ 2 < delta_bound ^ 2 := by
      have h1 : δ_act ^ 2 ≤ (11 / 20 : ℝ) ^ 2 * ((80 / 513 : ℝ) * mu_val * H_max_val ^ 2) := by
        dsimp only [δ_act]
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hcs.trans (mul_le_mul hsum_e2 hsum_H2
          (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _))
          (mul_nonneg (by norm_num) (by
            rw [mu_val, x_ratio, Delta_val, cert_H_max_eq, cert_Hbar_eq]; norm_num [h0_floor])))
      have h2 : (11 / 20 : ℝ) ^ 2 * ((80 / 513 : ℝ) * mu_val * H_max_val ^ 2) =
          (11 * H_max_val / 20) ^ 2 * (80 / 513 : ℝ) * mu_val := by ring
      linarith [cert_delta_sq]
    nlinarith [show (0 : ℝ) < delta_bound by norm_num [delta_bound]]
  -- Now assemble the Minkowski inclusion `t_bar +ᵥ ((Hstar/48) • P_tet + (5*Hstar/48) • (-P_tet)) ⊆ K' + δ_act • D_body`!
  let t_bar : Rd 3 := (1 / 4 : ℝ) • ∑ i : Fin 4, starCentroid K' i
  have hQ_sub : ∀ i : Fin 4,
      starCentroid K' i +ᵥ ((H i / 3) • ((-g_template i) +ᵥ U_template i)) ⊆
        K' + (es i * H i * (11 / 20)) • D_body := by
    intro i
    have ⟨hT, hKsub, hHpos, hvol, _⟩ := starTet_props hK'comp hPK' hminK' (α := 1 / 13) (by norm_num) (by norm_num) i
    have ⟨hAI_i, hTeq_i⟩ := starTet_eq_convexHull_starVert hHpos
    have hCe_i : C_fun (es i) =
        (volume (convexHull ℝ (Set.range (starVert K' i)))).toReal / minEnclosingVol K' := by
      rw [← hTeq_i, hvol, hminK', hesC i, div_pow, hHstar3]
      dsimp only [H, Hstar_cubed]; ring
    have hcent := centroid_tet_subset hK'comp hK'conv ⟨0, hPK' zero_mem_P_tet⟩ (by linarith)
      hAI_i (hTeq_i ▸ hKsub) (hes0 i) ((hes20 i).trans (by norm_num)) hCe_i
    dsimp only at hcent
    rw [starCentroidTet_eq hHpos, ← hTeq_i, starTet_diff_eq hHpos] at hcent
    refine hcent.trans (Set.add_subset_add Subset.rfl ?_)
    rw [smul_smul]
    have hsubD := template_inclusions.2 i
    calc (es i * H i) • (U_template i + (-U_template i))
        ⊆ (es i * H i) • ((11 / 20 : ℝ) • D_body) :=
          Set.smul_set_mono hsubD
      _ = (es i * H i * (11 / 20)) • D_body := by
          ext z; simp [Set.mem_smul_set, smul_smul, mul_assoc]
  -- Since `0 ∈ (-g_template i) +ᵥ U_template i` and `Hstar ≤ H i`, shrink each `H i / 3` to `Hstar / 3`!
  have hQ_shrink : ∀ i : Fin 4,
      starCentroid K' i +ᵥ ((Hstar / 3) • ((-g_template i) +ᵥ U_template i)) ⊆
        K' + (es i * H i * (11 / 20)) • D_body := fun i => by
    refine Subset.trans ?_ (hQ_sub i)
    rintro _ ⟨w, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨(H i / 3) • ((Hstar / H i) • u), ?_, ?_⟩
    · refine ⟨(Hstar / H i) • u, ?_, rfl⟩
      have h0mem : (0 : Rd 3) ∈ (-g_template i) +ᵥ U_template i :=
        ⟨g_template i, g_template_mem_U_template i, by change -g_template i + g_template i = 0; abel⟩
      have hconv : Convex ℝ ((-g_template i) +ᵥ U_template i) := (convex_convexHull ℝ _).vadd _
      let r := Hstar / H i
      have hr0 : 0 ≤ r := div_nonneg hHstar_pos.le (hstar_props i).2.le
      have hr1 : r ≤ 1 := (div_le_one (hstar_props i).2).mpr (hstar_props i).1
      have := hconv h0mem hu (sub_nonneg.mpr hr1) hr0 (by ring)
      simpa [smul_zero] using this
    · congr 1; rw [smul_smul]; congr 1; field_simp [(hstar_props i).2.ne']
  -- Average the four inclusions!
  have havg_incl : t_bar +ᵥ ((Hstar / 48) • P_tet + (5 * Hstar / 48) • (-P_tet)) ⊆
      K' + δ_act • P_tet + δ_act • (-P_tet) := by
    have hD_conv : Convex ℝ D_body := P_tet_isHPolytope.convex.add P_tet_isHPolytope.convex.neg
    rintro x ⟨_, ⟨_, ⟨p, hp, rfl⟩, _, ⟨q', hq', rfl⟩, rfl⟩, rfl⟩
    let q := -q'
    have hq : q ∈ P_tet := hq'
    have hq'eq : q' = -q := (neg_neg q').symm
    rw [hq'eq]
    -- Use `template_inclusions.1`: `(1/4) • p + (5/4) • (-q) ∈ U_0 + U_1 + U_2 + U_3`.
    have hUmem : (1 / 4 : ℝ) • p + (5 / 4 : ℝ) • (-q) ∈
        U_template 0 + U_template 1 + U_template 2 + U_template 3 :=
      template_inclusions.1 ⟨(1 / 4 : ℝ) • p, ⟨p, hp, rfl⟩, (5 / 4 : ℝ) • (-q),
        ⟨-q, show -(-q) ∈ P_tet by simpa using hq, rfl⟩, rfl⟩
    rcases hUmem with ⟨_, ⟨_, ⟨u0, hu0, u1, hu1, rfl⟩, u2, hu2, rfl⟩, u3, hu3, hu_eq⟩
    let us : Fin 4 → Rd 3 := ![u0, u1, u2, u3]
    have hus : ∀ i : Fin 4, us i ∈ U_template i := fun i => by fin_cases i <;> assumption
    have hmem_i : ∀ i : Fin 4,
        starCentroid K' i + (Hstar / 3) • (-g_template i + us i) ∈
          K' + (es i * H i * (11 / 20)) • D_body := fun i =>
      hQ_shrink i ⟨(Hstar / 3) • (-g_template i + us i),
        ⟨-g_template i + us i, ⟨us i, hus i, rfl⟩, rfl⟩, rfl⟩
    have hmem_ex : ∀ i : Fin 4, ∃ k ∈ K', ∃ d ∈ D_body,
        k + (es i * H i * (11 / 20)) • d = starCentroid K' i + (Hstar / 3) • (-g_template i + us i) := fun i => by
      obtain ⟨k, hk, _, ⟨d, hd, rfl⟩, heq⟩ := hmem_i i
      exact ⟨k, hk, d, hd, heq⟩
    choose ks hks ds hds hsum_i using hmem_ex
    -- Average `ks i` (in `K'` by convexity) and `(es i * H i * 11/20) • ds i` (in `δ_act • D_body` by convexity)!
    let k_avg : Rd 3 := (1 / 4 : ℝ) • ∑ i : Fin 4, ks i
    have hk_avg : k_avg ∈ K' := by
      have hcm : k_avg = Finset.univ.centerMass (fun _ : Fin 4 => (1 / 4 : ℝ)) ks := by
        dsimp only [k_avg]
        rw [Finset.centerMass_eq_of_sum_1 _ _ (by simp), Finset.smul_sum]
      rw [hcm]
      exact hK'conv.centerMass_mem (fun _ _ => by norm_num) (by norm_num) (fun i _ => hks i)
    let d_sum : Rd 3 := (1 / 4 : ℝ) • ∑ i : Fin 4, (es i * H i * (11 / 20)) • ds i
    have hd_mem : d_sum ∈ δ_act • D_body := by
      rcases eq_or_lt_of_le hδ_nn with hδ0 | hδp
      · have he0 : ∀ i : Fin 4, es i * H i * (11 / 20) = 0 := fun i => by
          have hnn : ∀ j : Fin 4, 0 ≤ es j * H j := fun j => mul_nonneg (hes0 j) (hstar_props j).2.le
          have hsum0 : ∑ j : Fin 4, es j * H j = 0 := by dsimp [δ_act] at hδ0; linarith
          have hle := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
          have : es i * H i = 0 := le_antisymm (by linarith) (hnn i)
          rw [this, zero_mul]
        have hd0 : d_sum = 0 := by simp [d_sum, he0]
        rw [hd0, ← hδ0]; exact ⟨0, ⟨0, zero_mem_P_tet, 0, by simp [zero_mem_P_tet], add_zero 0⟩, zero_smul _ _⟩
      · let wt : Fin 4 → ℝ := fun i => (1 / 4 : ℝ) * (es i * H i * (11 / 20)) / δ_act
        have hwt0 : ∀ i : Fin 4, 0 ≤ wt i := fun i =>
          div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (hes0 i) (hstar_props i).2.le) (by norm_num))) hδp.le
        have hwt1 : ∑ i : Fin 4, wt i = 1 := by
          simp only [wt, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
          have : (1 / 4 : ℝ) * ((∑ i : Fin 4, es i * H i) * (11 / 20)) = δ_act := by dsimp [δ_act]; ring
          rw [this, div_self hδp.ne']
        have hd_in : Finset.univ.centerMass wt ds ∈ D_body :=
          hD_conv.centerMass_mem (fun i _ => hwt0 i) (by linarith) (fun i _ => hds i)
        refine ⟨Finset.univ.centerMass wt ds, hd_in, ?_⟩
        change δ_act • Finset.univ.centerMass wt ds = d_sum
        rw [Finset.centerMass_eq_of_sum_1 _ _ hwt1, Finset.smul_sum]
        dsimp only [d_sum]; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, smul_smul]
        congr 1; dsimp only [wt]; field_simp [hδp.ne']
    rcases hd_mem with ⟨_, ⟨p', hp', q'', hq'', rfl⟩, hd_eq⟩
    let q' := -q''
    have hq' : q' ∈ P_tet := hq''
    have hq''eq : q'' = -q' := (neg_neg q'').symm
    rw [hq''eq] at hd_eq
    change δ_act • (p' + -q') = d_sum at hd_eq
    refine ⟨k_avg + δ_act • p', Set.add_mem_add hk_avg ⟨p', hp', rfl⟩,
      δ_act • (-q'), ⟨-q', show -(-q') ∈ P_tet by simpa using hq', rfl⟩, ?_⟩
    have havg_eq : t_bar + ((Hstar / 48) • p + (5 * Hstar / 48) • (-q)) =
        (1 / 4 : ℝ) • ∑ i : Fin 4, (starCentroid K' i + (Hstar / 3) • (-g_template i + us i)) := by
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, sum_g_template, neg_zero, zero_add, smul_add, smul_smul]
      have hus_sum : ∑ i : Fin 4, us i = (1 / 4 : ℝ) • p + (5 / 4 : ℝ) • (-q) := by
        rw [Fin.sum_univ_four]
        exact hu_eq
      rw [hus_sum]; dsimp only [t_bar]; module
    have havg_rhs : (1 / 4 : ℝ) • ∑ i : Fin 4, (starCentroid K' i + (Hstar / 3) • (-g_template i + us i)) =
        k_avg + d_sum := by
      have h1 : ∑ i : Fin 4, (starCentroid K' i + (Hstar / 3) • (-g_template i + us i)) =
          ∑ i : Fin 4, (ks i + (es i * H i * (11 / 20)) • ds i) :=
        Finset.sum_congr rfl fun i _ => (hsum_i i).symm
      rw [h1, Finset.sum_add_distrib, smul_add]
    change k_avg + δ_act • p' + δ_act • (-q') = t_bar + ((Hstar / 48) • p + (5 * Hstar / 48) • (-q))
    rw [havg_eq, havg_rhs, ← hd_eq, smul_add, add_assoc]
  -- Apply `mixedVolume_inclusion_bound`!
  have hmv := mixedVolume_inclusion_bound hK'comp hK'conv hPK'
    (by positivity : 0 ≤ Hstar / 48) (by positivity : 0 ≤ 5 * Hstar / 48) hδ_nn hδ_nn havg_incl
  -- Final numerical contradiction with `r ≤ R_val`!
  have h1 : h0_floor / 48 - delta_bound ≤ Hstar / 48 - δ_act := by linarith
  have h2 : 5 * h0_floor / 48 - delta_bound ≤ 5 * Hstar / 48 - δ_act := by linarith
  have h3 : (h0_floor / 48 - delta_bound) * l_val + (5 * h0_floor / 48 - delta_bound) * b_val ≤
      (Hstar / 48 - δ_act) * L_param K' + (5 * Hstar / 48 - δ_act) * B_param K' := by
    nlinarith [cert_final_coeff1_pos, cert_final_coeff2_pos,
      show (0 : ℝ) < l_val by norm_num [l_val], show (0 : ℝ) < b_val by norm_num [b_val]]
  linarith [cert_final_contradiction]

/-! ### Section 8: Lower endpoint `m([0, 1]³) = 9 / 2` -/

/-- The unit cube `[0, 1]³` in `Rd 3`. -/
def unitCube01 : Set (Rd 3) :=
  { x | ∀ j : Fin 3, 0 ≤ x j ∧ x j ≤ 1 }

private def edge3R (p q : Fin 4) (i : Fin 3) : ℝ :=
  (if p = i.castSucc then 1 else 0) - (if q = i.castSucc then 1 else 0)

private lemma edge3R_abs_le_one (p q : Fin 4) (i : Fin 3) : |edge3R p q i| ≤ 1 := by
  dsimp only [edge3R]; split_ifs <;> norm_num

private lemma edge3R_mul_nonpos (p q : Fin 4) {i j : Fin 3} (hij : i ≠ j) :
    edge3R p q i * edge3R p q j ≤ 0 := by
  dsimp only [edge3R]
  by_cases hp1 : p = i.castSucc <;> by_cases hq1 : q = i.castSucc <;>
    by_cases hp2 : p = j.castSucc <;> by_cases hq2 : q = j.castSucc
  all_goals first
    | exact absurd (Fin.castSucc_inj.mp (hp1.symm.trans hp2)) hij
    | exact absurd (Fin.castSucc_inj.mp (hq1.symm.trans hq2)) hij
    | simp [hp1, hq1, hp2, hq2, hij, hij.symm]

private lemma edge3R_sum_zero {p q : Fin 4} (hp : p ≠ 3) (hq : q ≠ 3) :
    edge3R p q 0 + edge3R p q 1 + edge3R p q 2 = 0 := by
  fin_cases p <;> fin_cases q <;> simp_all [edge3R]

private lemma abs_det2_edge3R_le_one (p₁ q₁ p₂ q₂ : Fin 4) {r₁ r₂ : Fin 3} (hrr : r₁ ≠ r₂) :
    |edge3R p₁ q₁ r₁ * edge3R p₂ q₂ r₂ - edge3R p₂ q₂ r₁ * edge3R p₁ q₁ r₂| ≤ 1 := by
  set x := edge3R p₁ q₁ r₁ * edge3R p₂ q₂ r₂
  set y := edge3R p₂ q₂ r₁ * edge3R p₁ q₁ r₂
  have hx : |x| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (edge3R_abs_le_one p₁ q₁ r₁) (abs_nonneg _) (edge3R_abs_le_one p₂ q₂ r₂)
  have hy : |y| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (edge3R_abs_le_one p₂ q₂ r₁) (abs_nonneg _) (edge3R_abs_le_one p₁ q₁ r₂)
  have hxy : 0 ≤ x * y := by
    have heq : x * y = (edge3R p₁ q₁ r₁ * edge3R p₁ q₁ r₂) * (edge3R p₂ q₂ r₁ * edge3R p₂ q₂ r₂) := by ring
    rw [heq]
    exact mul_nonneg_of_nonpos_of_nonpos (edge3R_mul_nonpos p₁ q₁ hrr) (edge3R_mul_nonpos p₂ q₂ hrr)
  rcases mul_nonneg_iff.mp hxy with ⟨hx0, hy0⟩ | ⟨hx0, hy0⟩
  · exact abs_le.mpr ⟨by linarith [(abs_le.mp hy).2], by linarith [(abs_le.mp hx).2]⟩
  · exact abs_le.mpr ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hy).1]⟩

/-- Helper: every `3 × 3` matrix whose columns are differences `e_{p_j} - e_{q_j}` of standard
basis vectors of `ℝ⁴` (restricted to the first 3 rows) has determinant in `{-1, 0, 1}`. -/
private lemma det_K4_edges_abs_le_one (p₀ q₀ p₁ q₁ p₂ q₂ : Fin 4) :
    |(Matrix.of fun i j : Fin 3 =>
      let p : Fin 4 := match j with | 0 => p₀ | 1 => p₁ | 2 => p₂
      let q : Fin 4 := match j with | 0 => q₀ | 1 => q₁ | 2 => q₂
      ((if p = i.castSucc then (1 : ℝ) else 0) - (if q = i.castSucc then 1 else 0))).det| ≤ 1 := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply]
  change |edge3R p₀ q₀ 0 * edge3R p₁ q₁ 1 * edge3R p₂ q₂ 2 -
    edge3R p₀ q₀ 0 * edge3R p₂ q₂ 1 * edge3R p₁ q₁ 2 -
    edge3R p₁ q₁ 0 * edge3R p₀ q₀ 1 * edge3R p₂ q₂ 2 +
    edge3R p₁ q₁ 0 * edge3R p₂ q₂ 1 * edge3R p₀ q₀ 2 +
    edge3R p₂ q₂ 0 * edge3R p₀ q₀ 1 * edge3R p₁ q₁ 2 -
    edge3R p₂ q₂ 0 * edge3R p₁ q₁ 1 * edge3R p₀ q₀ 2| ≤ 1
  -- Helper when a column `(p, q)` has `p = 3 ∨ q = 3`: at most one row is nonzero (`±1`),
  -- reducing the `3 × 3` determinant to `0` or `±` a `2 × 2` determinant!
  have hcol_has3 : ∀ (p q a₁ b₁ a₂ b₂ : Fin 4), p = 3 ∨ q = 3 →
      |edge3R p q 0 * (edge3R a₁ b₁ 1 * edge3R a₂ b₂ 2 - edge3R a₂ b₂ 1 * edge3R a₁ b₁ 2) -
       edge3R p q 1 * (edge3R a₁ b₁ 0 * edge3R a₂ b₂ 2 - edge3R a₂ b₂ 0 * edge3R a₁ b₁ 2) +
       edge3R p q 2 * (edge3R a₁ b₁ 0 * edge3R a₂ b₂ 1 - edge3R a₂ b₂ 0 * edge3R a₁ b₁ 1)| ≤ 1 := by
    intro p q a₁ b₁ a₂ b₂ hpq
    have hc0 : (0 : Fin 3).castSucc = 0 := rfl
    have hc1 : (1 : Fin 3).castSucc = 1 := rfl
    have hc2 : (2 : Fin 3).castSucc = 2 := rfl
    have hev : ∀ (x y : Fin 4) (r : Fin 3),
        edge3R x y r = (if x = r.castSucc then 1 else 0) - (if y = r.castSucc then 1 else 0) :=
      fun _ _ _ => rfl
    rcases hpq with rfl | rfl
    · match q with
      | 0 =>
        rw [hev 3 0 0, hev 3 0 1, hev 3 0 2]
        simp only [hc0, hc1, hc2, Fin.reduceEq, ↓reduceIte, sub_zero, zero_sub, zero_mul, neg_one_mul, add_zero]
        rw [abs_neg]; exact abs_det2_edge3R_le_one a₁ b₁ a₂ b₂ (by decide : (1 : Fin 3) ≠ 2)
      | 1 =>
        rw [hev 3 1 0, hev 3 1 1, hev 3 1 2]
        simp only [hc0, hc1, hc2, Fin.reduceEq, ↓reduceIte, sub_zero, zero_sub, zero_mul, neg_one_mul,
          zero_sub, sub_neg_eq_add, zero_add, add_zero]
        exact abs_det2_edge3R_le_one a₁ b₁ a₂ b₂ (by decide : (0 : Fin 3) ≠ 2)
      | 2 =>
        rw [hev 3 2 0, hev 3 2 1, hev 3 2 2]
        simp only [hc0, hc1, hc2, Fin.reduceEq, ↓reduceIte, sub_zero, zero_sub, zero_mul, neg_one_mul, zero_add]
        rw [abs_neg]; exact abs_det2_edge3R_le_one a₁ b₁ a₂ b₂ (by decide : (0 : Fin 3) ≠ 1)
      | 3 =>
        rw [hev 3 3 0, hev 3 3 1, hev 3 3 2]
        simp only [hc0, hc1, hc2, Fin.reduceEq, ↓reduceIte, sub_self, zero_mul, add_zero, abs_zero]
        norm_num
    · match p with
      | 0 =>
        rw [hev 0 3 0, hev 0 3 1, hev 0 3 2]
        simp only [hc0, hc1, hc2, Fin.reduceEq, ↓reduceIte, sub_zero, zero_mul, one_mul, add_zero]
        exact abs_det2_edge3R_le_one a₁ b₁ a₂ b₂ (by decide : (1 : Fin 3) ≠ 2)
      | 1 =>
        rw [hev 1 3 0, hev 1 3 1, hev 1 3 2]
        simp only [hc0, hc1, hc2, Fin.reduceEq, ↓reduceIte, sub_zero, zero_mul, one_mul, zero_sub, add_zero]
        rw [abs_neg]; exact abs_det2_edge3R_le_one a₁ b₁ a₂ b₂ (by decide : (0 : Fin 3) ≠ 2)
      | 2 =>
        rw [hev 2 3 0, hev 2 3 1, hev 2 3 2]
        simp only [hc0, hc1, hc2, Fin.reduceEq, ↓reduceIte, sub_zero, zero_mul, one_mul, zero_add]
        exact abs_det2_edge3R_le_one a₁ b₁ a₂ b₂ (by decide : (0 : Fin 3) ≠ 1)
      | 3 =>
        rw [hev 3 3 0, hev 3 3 1, hev 3 3 2]
        simp only [hc0, hc1, hc2, Fin.reduceEq, ↓reduceIte, sub_self, zero_mul, add_zero, abs_zero]
        norm_num
  by_cases h0 : p₀ = 3 ∨ q₀ = 3
  · convert hcol_has3 p₀ q₀ p₁ q₁ p₂ q₂ h0 using 2; ring
  · by_cases h1 : p₁ = 3 ∨ q₁ = 3
    · rw [← abs_neg]; convert hcol_has3 p₁ q₁ p₀ q₀ p₂ q₂ h1 using 2; ring
    · by_cases h2 : p₂ = 3 ∨ q₂ = 3
      · convert hcol_has3 p₂ q₂ p₀ q₀ p₁ q₁ h2 using 2; ring
      · push Not at h0 h1 h2
        have s0 := edge3R_sum_zero h0.1 h0.2
        have s1 := edge3R_sum_zero h1.1 h1.2
        have s2 := edge3R_sum_zero h2.1 h2.2
        have hdet0 : edge3R p₀ q₀ 0 * edge3R p₁ q₁ 1 * edge3R p₂ q₂ 2 -
            edge3R p₀ q₀ 0 * edge3R p₂ q₂ 1 * edge3R p₁ q₁ 2 -
            edge3R p₁ q₁ 0 * edge3R p₀ q₀ 1 * edge3R p₂ q₂ 2 +
            edge3R p₁ q₁ 0 * edge3R p₂ q₂ 1 * edge3R p₀ q₀ 2 +
            edge3R p₂ q₂ 0 * edge3R p₀ q₀ 1 * edge3R p₁ q₁ 2 -
            edge3R p₂ q₂ 0 * edge3R p₁ q₁ 1 * edge3R p₀ q₀ 2 = 0 := by
          have e0 : edge3R p₀ q₀ 2 = -(edge3R p₀ q₀ 0 + edge3R p₀ q₀ 1) := by linarith
          have e1 : edge3R p₁ q₁ 2 = -(edge3R p₁ q₁ 0 + edge3R p₁ q₁ 1) := by linarith
          have e2 : edge3R p₂ q₂ 2 = -(edge3R p₂ q₂ 0 + edge3R p₂ q₂ 1) := by linarith
          rw [e0, e1, e2]; ring
        rw [hdet0, abs_zero]; norm_num

/-- **Section 8 (Lower endpoint):** The minimum volume of a tetrahedron enclosing the unit cube
`[0, 1]³` is exactly `9 / 2`. -/
theorem unitCube_minEnclosingVol : minEnclosingVol unitCube01 = 9 / 2 := by
  -- Upper bound: `T_cube = (3 : ℝ) • stdSimplex3` encloses `unitCube01` and has volume `9 / 2`.
  let v_cube : Fin 4 → Rd 3
    | 0 => 0
    | 1 => !₂[(3 : ℝ), 0, 0]
    | 2 => !₂[(0 : ℝ), 3, 0]
    | 3 => !₂[(0 : ℝ), 0, 3]
  have hAI_cube : AffineIndependent ℝ v_cube := by
    rw [affineIndependent_iff_tetEdgeMatrix_det_ne_zero, Matrix.det_fin_three]
    simp [tetEdgeMatrix, v_cube]
  have hvol_cube : (volume (convexHull ℝ (Set.range v_cube))).toReal = 9 / 2 := by
    rw [volume_convexHull_fin4, Matrix.det_fin_three]
    simp [tetEdgeMatrix, v_cube]; norm_num
  have hsub_cube : unitCube01 ⊆ convexHull ℝ (Set.range v_cube) := by
    intro x hx
    rw [convexHull_fin4_eq_vadd_image]
    let a : Rd 3 := (1 / 3 : ℝ) • x
    refine ⟨tetEdgeMap v_cube a, ⟨a, ?_, rfl⟩, ?_⟩
    · refine ⟨by change 0 ≤ (1 / 3 : ℝ) * x 0; linarith [(hx 0).1],
        by change 0 ≤ (1 / 3 : ℝ) * x 1; linarith [(hx 1).1],
        by change 0 ≤ (1 / 3 : ℝ) * x 2; linarith [(hx 2).1], ?_⟩
      change (1 / 3 : ℝ) * x 0 + (1 / 3 : ℝ) * x 1 + (1 / 3 : ℝ) * x 2 ≤ 1
      linarith [(hx 0).2, (hx 1).2, (hx 2).2]
    · ext k
      change (v_cube 0 + tetEdgeMap v_cube a) k = x k
      rw [PiLp.add_apply, tetEdgeMap_apply]
      fin_cases k <;> simp [Fin.sum_univ_three, v_cube, a]
  have hSbdd : BddBelow { vol : ℝ | ∃ T, IsTetrahedron T ∧ unitCube01 ⊆ T ∧ vol = (volume T).toReal } :=
    ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact ENNReal.toReal_nonneg⟩
  have hle : minEnclosingVol unitCube01 ≤ 9 / 2 := by
    rw [← hvol_cube]
    exact csInf_le hSbdd ⟨_, ⟨v_cube, hAI_cube, rfl⟩, hsub_cube, rfl⟩
  -- Lower bound: every enclosing tetrahedron `T = conv(v)` has volume `≥ 9 / 2`!
  have hge : 9 / 2 ≤ minEnclosingVol unitCube01 := by
    have hSne : { vol : ℝ | ∃ T, IsTetrahedron T ∧ unitCube01 ⊆ T ∧ vol = (volume T).toReal }.Nonempty :=
      ⟨9 / 2, _, ⟨v_cube, hAI_cube, rfl⟩, hsub_cube, hvol_cube.symm⟩
    refine le_csInf hSne ?_
    rintro _ ⟨T, ⟨v, hAI, rfl⟩, hKT, rfl⟩
    -- Express `T = convexHull ℝ (Set.range v)` in slack half-space form `{ x | ∀ i, ⟪n i, x⟫ ≤ h i }`
    -- via the inverse of `M = tetEdgeMap v`: `n 0, n 1, n 2` are the rows of `-M⁻¹`, `n 3 = -(n 0 + n 1 + n 2)`!
    let M_mat := tetEdgeMatrix v
    have hMdet : M_mat.det ≠ 0 := (affineIndependent_iff_tetEdgeMatrix_det_ne_zero v).mp hAI
    let Minv : Matrix (Fin 3) (Fin 3) ℝ := M_mat⁻¹
    have hMinv_mul : Minv * M_mat = 1 := Matrix.nonsing_inv_mul M_mat (isUnit_iff_ne_zero.mpr hMdet)
    have hMinv_det : Minv.det = M_mat.det⁻¹ := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    -- Normals: `n j` (`j = 0,1,2`) is `-row j of Minv`, `n 3` is `sum of rows of Minv`!
    let n : Fin 4 → Rd 3
      | 0 => WithLp.toLp 2 (fun c : Fin 3 => -Minv 0 c)
      | 1 => WithLp.toLp 2 (fun c : Fin 3 => -Minv 1 c)
      | 2 => WithLp.toLp 2 (fun c : Fin 3 => -Minv 2 c)
      | 3 => WithLp.toLp 2 (fun c : Fin 3 => Minv 0 c + Minv 1 c + Minv 2 c)
    have hsum_n : ∑ i : Fin 4, n i = 0 := by
      ext c; simp [Fin.sum_univ_four, n]; ring
    have hN_det : (Matrix.of fun r c : Fin 3 => n r.castSucc c).det = -Minv.det := by
      rw [Matrix.det_fin_three, Matrix.det_fin_three]
      simp [n]; ring
    let h : Fin 4 → ℝ
      | 0 => ⟪n 0, v 0⟫
      | 1 => ⟪n 1, v 0⟫
      | 2 => ⟪n 2, v 0⟫
      | 3 => ⟪n 3, v 0⟫ + 1
    have hH_eq : ∑ i : Fin 4, h i = 1 := by
      simp only [Fin.sum_univ_four, h]
      have h0 : ⟪n 0, v 0⟫ + ⟪n 1, v 0⟫ + ⟪n 2, v 0⟫ + ⟪n 3, v 0⟫ = 0 := by
        have := congrArg (fun z => ⟪z, v 0⟫) hsum_n
        rw [sum_inner, inner_zero_left, Fin.sum_univ_four] at this; exact this
      linarith
    -- Check `T ⊆ { x | ∀ i, ⟪n i, x⟫ ≤ h i }`: suffices to check the 4 vertices `v k`!
    have hT_sub : convexHull ℝ (Set.range v) ⊆ { x : Rd 3 | ∀ i : Fin 4, ⟪n i, x⟫ ≤ h i } := by
      refine convexHull_min ?_ (fun x hx y hy a b ha hb hab i => by
        change ⟪n i, a • x + b • y⟫ ≤ h i
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        calc a * ⟪n i, x⟫ + b * ⟪n i, y⟫ ≤ a * h i + b * h i :=
              add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
          _ = h i := by rw [← add_mul, hab, one_mul])
      rintro _ ⟨k, rfl⟩ i
      have hprod_entry : ∀ r c : Fin 3, ∑ s : Fin 3, Minv r s * (v c.succ s - v 0 s) = if r = c then 1 else 0 := by
        intro r c
        have := congrFun (congrFun hMinv_mul r) c
        simpa [Matrix.mul_apply, M_mat, tetEdgeMatrix, Matrix.one_apply] using this
      have hs0 : (0 : Fin 3).succ = 1 := rfl
      have hs1 : (1 : Fin 3).succ = 2 := rfl
      have hs2 : (2 : Fin 3).succ = 3 := rfl
      match k with
      | 0 => match i with | 0 => simp [h] | 1 => simp [h] | 2 => simp [h] | 3 => simp [h]
      | 1 =>
        have h0 := hprod_entry 0 0; have h1 := hprod_entry 1 0; have h2 := hprod_entry 2 0
        simp only [Fin.sum_univ_three, hs0, Fin.reduceEq, ↓reduceIte] at h0 h1 h2
        match i with
        | 0 => simp only [h, n, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, Fin.sum_univ_three]; linarith
        | 1 => simp only [h, n, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, Fin.sum_univ_three]; linarith
        | 2 => simp only [h, n, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, Fin.sum_univ_three]; linarith
        | 3 => simp only [h, n, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, Fin.sum_univ_three]; linarith
      | 2 =>
        have h0 := hprod_entry 0 1; have h1 := hprod_entry 1 1; have h2 := hprod_entry 2 1
        simp only [Fin.sum_univ_three, hs1, Fin.reduceEq, ↓reduceIte] at h0 h1 h2
        match i with
        | 0 => simp only [h, n, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, Fin.sum_univ_three]; linarith
        | 1 => simp only [h, n, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, Fin.sum_univ_three]; linarith
        | 2 => simp only [h, n, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, Fin.sum_univ_three]; linarith
        | 3 => simp only [h, n, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, Fin.sum_univ_three]; linarith
      | 3 =>
        have h0 := hprod_entry 0 2; have h1 := hprod_entry 1 2; have h2 := hprod_entry 2 2
        simp only [Fin.sum_univ_three, hs2, Fin.reduceEq, ↓reduceIte] at h0 h1 h2
        match i with
        | 0 => simp only [h, n, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, Fin.sum_univ_three]; linarith
        | 1 => simp only [h, n, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, Fin.sum_univ_three]; linarith
        | 2 => simp only [h, n, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, Fin.sum_univ_three]; linarith
        | 3 => simp only [h, n, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, Fin.sum_univ_three]; linarith
    -- Since `unitCube01 ⊆ T ⊆ { x | ∀ i, ⟪n i, x⟫ ≤ h i }`, we have `∑_{j : Fin 3} max (n i j) 0 ≤ h i`!
    have hhi_ge : ∀ i : Fin 4, ∑ j : Fin 3, max (n i j) 0 ≤ h i := by
      intro i
      let x_i : Rd 3 := WithLp.toLp 2 (fun j : Fin 3 => if 0 ≤ n i j then (1 : ℝ) else 0)
      have hx_in : x_i ∈ unitCube01 := fun j => by
        change 0 ≤ (if 0 ≤ n i j then (1 : ℝ) else 0) ∧ (if 0 ≤ n i j then (1 : ℝ) else 0) ≤ 1
        split_ifs <;> norm_num
      have hle_i := hT_sub (hKT hx_in) i
      have heq_i : ⟪n i, x_i⟫ = ∑ j : Fin 3, max (n i j) 0 := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, x_i]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hj
        · rw [one_mul, max_eq_left hj]
        · rw [zero_mul, max_eq_right (le_of_not_ge hj)]
      linarith
    -- Define `a j = ∑ i : Fin 4, max (n i j) 0` for each coordinate `j : Fin 3`.
    let a : Fin 3 → ℝ := fun j => ∑ i : Fin 4, max (n i j) 0
    have ha_sum : a 0 + a 1 + a 2 ≤ 1 := by
      have h1 : a 0 + a 1 + a 2 = ∑ i : Fin 4, ∑ j : Fin 3, max (n i j) 0 := by
        rw [Finset.sum_comm]; simp [Fin.sum_univ_three, a]
      rw [h1, ← hH_eq]
      exact Finset.sum_le_sum fun i _ => hhi_ge i
    have ha_nn : ∀ j : Fin 3, 0 ≤ a j := fun j => Finset.sum_nonneg fun i _ => le_max_right _ _
    -- Prove `|det(n 0, n 1, n 2)| ≤ a 0 * a 1 * a 2` via the explicit zero-sum transport decomposition!
    have hdet_le_a : |(Matrix.of fun r c : Fin 3 => n r.castSucc c).det| ≤ a 0 * a 1 * a 2 := by
      by_cases ha0 : a 0 = 0 ∨ a 1 = 0 ∨ a 2 = 0
      · -- If some `a j = 0`, then column `j` of `n` is identically `0`, so `det = 0`!
        have hcol0 : ∀ j : Fin 3, a j = 0 → ∀ i : Fin 4, n i j = 0 := fun j hj => by
          have hle0 : ∀ i : Fin 4, n i j ≤ 0 := fun i => by
            have h1 : max (n i j) 0 ≤ a j :=
              Finset.single_le_sum (f := fun k : Fin 4 => max (n k j) 0)
                (fun k _ => le_max_right _ _) (Finset.mem_univ i)
            linarith [le_max_left (n i j) 0]
          have hsum0 : ∑ i : Fin 4, n i j = 0 := by
            have := congrArg (fun z : Rd 3 => z j) hsum_n; simpa [Finset.sum_apply] using this
          intro i
          by_contra hne
          have hlt : n i j < 0 := lt_of_le_of_ne (hle0 i) hne
          have hsum_lt : ∑ k : Fin 4, n k j < 0 := by
            have hsplit := Finset.add_sum_erase Finset.univ (fun k => n k j) (Finset.mem_univ i)
            have hrest : ∑ k ∈ Finset.univ.erase i, n k j ≤ 0 :=
              Finset.sum_nonpos fun k _ => hle0 k
            linarith
          linarith
        have hdet0 : (Matrix.of fun r c : Fin 3 => n r.castSucc c).det = 0 := by
          rw [Matrix.det_fin_three]; simp only [Matrix.of_apply]
          rcases ha0 with h | h | h
          · simp [hcol0 0 h]
          · simp [hcol0 1 h]
          · simp [hcol0 2 h]
        rw [hdet0, abs_zero]
        exact mul_nonneg (mul_nonneg (ha_nn 0) (ha_nn 1)) (ha_nn 2)
      · push Not at ha0
        have ha_pos : ∀ j : Fin 3, 0 < a j := fun j => by
          fin_cases j
          · exact lt_of_le_of_ne (ha_nn 0) (Ne.symm ha0.1)
          · exact lt_of_le_of_ne (ha_nn 1) (Ne.symm ha0.2.1)
          · exact lt_of_le_of_ne (ha_nn 2) (Ne.symm ha0.2.2)
        -- For each `j : Fin 3`, `∑ i, max (-n i j) 0 = a j` because `∑ i, n i j = 0`!
        have hneg_sum : ∀ j : Fin 3, ∑ i : Fin 4, max (-n i j) 0 = a j := fun j => by
          have h0 : ∑ i : Fin 4, n i j = 0 := by
            have := congrArg (fun z : Rd 3 => z j) hsum_n; simpa [Finset.sum_apply] using this
          have hdiff : ∀ i : Fin 4, max (n i j) 0 - max (-n i j) 0 = n i j := fun i => by
            rcases le_total 0 (n i j) with hi | hi
            · rw [max_eq_left hi, max_eq_right (by linarith)]; ring
            · rw [max_eq_right hi, max_eq_left (by linarith)]; ring
          have hsub : a j - ∑ i : Fin 4, max (-n i j) 0 = 0 := by
            dsimp only [a]; rw [← Finset.sum_sub_distrib]; simp_rw [hdiff]; exact h0
          linarith
        -- Explicit transport decomposition of each column `c : Fin 3`:
        -- `n r.castSucc c = ∑ p, ∑ q, (max (n p c) 0 * max (-n q c) 0 / a c) * (δ_{p, r} - δ_{q, r})`.
        let wt (c : Fin 3) (p q : Fin 4) : ℝ := max (n p c) 0 * max (-n q c) 0 / a c
        let ed (p q : Fin 4) (r : Fin 3) : ℝ :=
          (if p = r.castSucc then 1 else 0) - (if q = r.castSucc then 1 else 0)
        have hdecomp : ∀ (r c : Fin 3),
            n r.castSucc c = ∑ p : Fin 4, ∑ q : Fin 4, wt c p q * ed p q r := by
          intro r c
          simp only [ed, mul_sub, Finset.sum_sub_distrib]
          have h1 : ∑ p : Fin 4, ∑ q : Fin 4, wt c p q * (if p = r.castSucc then 1 else 0) =
              max (n r.castSucc c) 0 := by
            have hinner : ∀ p : Fin 4, ∑ q : Fin 4, wt c p q * (if p = r.castSucc then 1 else 0) =
                (if p = r.castSucc then 1 else 0) * max (n p c) 0 := fun p => by
              simp only [wt, mul_comm _ (if p = r.castSucc then (1 : ℝ) else 0), ← Finset.mul_sum,
                ← Finset.sum_div, ← Finset.mul_sum, hneg_sum c, mul_div_cancel_right₀ _ (ha_pos c).ne']
            simp_rw [hinner]
            simp
          have h2 : ∑ p : Fin 4, ∑ q : Fin 4, wt c p q * (if q = r.castSucc then 1 else 0) =
              max (-n r.castSucc c) 0 := by
            rw [Finset.sum_comm]
            have hinner : ∀ q : Fin 4, ∑ p : Fin 4, wt c p q * (if q = r.castSucc then 1 else 0) =
                (if q = r.castSucc then 1 else 0) * max (-n q c) 0 := fun q => by
              simp only [wt, mul_comm _ (if q = r.castSucc then (1 : ℝ) else 0), ← Finset.mul_sum,
                ← Finset.sum_div, ← Finset.sum_mul]
              have : ∑ p : Fin 4, max (n p c) 0 = a c := rfl
              rw [this, mul_div_cancel_left₀ _ (ha_pos c).ne']
            simp_rw [hinner]
            simp
          rw [h1, h2]
          rcases le_total 0 (n r.castSucc c) with hr | hr
          · rw [max_eq_left hr, max_eq_right (by linarith)]; ring
          · rw [max_eq_right hr, max_eq_left (by linarith)]; ring
        -- Expand `det(n)` as a 6-fold sum over `(p₀, q₀, p₁, q₁, p₂, q₂)` and apply triangle inequality + `det_K4_edges_abs_le_one`!
        have hdet_exp : (Matrix.of fun r c : Fin 3 => n r.castSucc c).det =
            ∑ p₀ : Fin 4, ∑ q₀ : Fin 4, ∑ p₁ : Fin 4, ∑ q₁ : Fin 4, ∑ p₂ : Fin 4, ∑ q₂ : Fin 4,
              wt 0 p₀ q₀ * wt 1 p₁ q₁ * wt 2 p₂ q₂ *
                (Matrix.of fun i j : Fin 3 =>
                  let p := match j with | 0 => p₀ | 1 => p₁ | 2 => p₂
                  let q := match j with | 0 => q₀ | 1 => q₁ | 2 => q₂
                  ed p q i).det := by
          have htri : ∀ (f₀ f₁ f₂ : Fin 4 → Fin 4 → ℝ),
              (∑ p₀ : Fin 4, ∑ q₀ : Fin 4, f₀ p₀ q₀) *
              ((∑ p₁ : Fin 4, ∑ q₁ : Fin 4, f₁ p₁ q₁) *
               (∑ p₂ : Fin 4, ∑ q₂ : Fin 4, f₂ p₂ q₂)) =
              ∑ p₀ : Fin 4, ∑ q₀ : Fin 4, ∑ p₁ : Fin 4, ∑ q₁ : Fin 4, ∑ p₂ : Fin 4, ∑ q₂ : Fin 4,
                f₀ p₀ q₀ * (f₁ p₁ q₁ * f₂ p₂ q₂) := fun f₀ f₁ f₂ => by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Matrix.det_fin_three]
          simp only [Matrix.of_apply, hdecomp]
          simp_rw [Matrix.det_fin_three, Matrix.of_apply]
          have hmul_sub_add : ∀ a b c d e f g h i : ℝ,
              a * e * i - a * f * h - b * d * i + b * f * g + c * d * h - c * e * g =
              a * (e * i) - a * (h * f) - d * (b * i) + d * (h * c) + g * (b * f) - g * (e * c) :=
            fun _ _ _ _ _ _ _ _ _ => by ring
          rw [hmul_sub_add]
          rw [htri, htri, htri, htri, htri, htri]
          simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p₀ _ => Finset.sum_congr rfl fun q₀ _ =>
            Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun q₁ _ =>
            Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun q₂ _ => ?_
          ring
        have hwt_nn : ∀ c p q, 0 ≤ wt c p q := fun c p q =>
          div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) (ha_pos c).le
        have hwt_sum : ∀ c : Fin 3, ∑ p : Fin 4, ∑ q : Fin 4, wt c p q = a c := fun c => by
          simp only [wt, ← Finset.sum_div, ← Finset.mul_sum, hneg_sum c, ← Finset.sum_mul]
          have : ∑ p : Fin 4, max (n p c) 0 = a c := rfl
          rw [this, mul_div_cancel_right₀ _ (ha_pos c).ne']
        rw [hdet_exp]
        calc |∑ p₀ : Fin 4, ∑ q₀ : Fin 4, ∑ p₁ : Fin 4, ∑ q₁ : Fin 4, ∑ p₂ : Fin 4, ∑ q₂ : Fin 4,
              wt 0 p₀ q₀ * wt 1 p₁ q₁ * wt 2 p₂ q₂ *
                (Matrix.of fun i j : Fin 3 =>
                  let p := match j with | 0 => p₀ | 1 => p₁ | 2 => p₂
                  let q := match j with | 0 => q₀ | 1 => q₁ | 2 => q₂
                  ed p q i).det|
            ≤ ∑ p₀ : Fin 4, ∑ q₀ : Fin 4, ∑ p₁ : Fin 4, ∑ q₁ : Fin 4, ∑ p₂ : Fin 4, ∑ q₂ : Fin 4,
              |wt 0 p₀ q₀ * wt 1 p₁ q₁ * wt 2 p₂ q₂ *
                (Matrix.of fun i j : Fin 3 =>
                  let p := match j with | 0 => p₀ | 1 => p₁ | 2 => p₂
                  let q := match j with | 0 => q₀ | 1 => q₁ | 2 => q₂
                  ed p q i).det| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
              exact Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ p₀ : Fin 4, ∑ q₀ : Fin 4, ∑ p₁ : Fin 4, ∑ q₁ : Fin 4, ∑ p₂ : Fin 4, ∑ q₂ : Fin 4,
              wt 0 p₀ q₀ * wt 1 p₁ q₁ * wt 2 p₂ q₂ := by
              refine Finset.sum_le_sum fun p₀ _ => Finset.sum_le_sum fun q₀ _ =>
                Finset.sum_le_sum fun p₁ _ => Finset.sum_le_sum fun q₁ _ =>
                Finset.sum_le_sum fun p₂ _ => Finset.sum_le_sum fun q₂ _ => ?_
              rw [abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (hwt_nn 0 p₀ q₀) (hwt_nn 1 p₁ q₁)) (hwt_nn 2 p₂ q₂))]
              have hd := det_K4_edges_abs_le_one p₀ q₀ p₁ q₁ p₂ q₂
              have hw_nn := mul_nonneg (mul_nonneg (hwt_nn 0 p₀ q₀) (hwt_nn 1 p₁ q₁)) (hwt_nn 2 p₂ q₂)
              nlinarith
          _ = a 0 * a 1 * a 2 := by
              calc ∑ p₀ : Fin 4, ∑ q₀ : Fin 4, ∑ p₁ : Fin 4, ∑ q₁ : Fin 4, ∑ p₂ : Fin 4, ∑ q₂ : Fin 4,
                      wt 0 p₀ q₀ * wt 1 p₁ q₁ * wt 2 p₂ q₂
                  = ∑ p₀ : Fin 4, ∑ q₀ : Fin 4, ∑ p₁ : Fin 4, ∑ q₁ : Fin 4,
                      wt 0 p₀ q₀ * wt 1 p₁ q₁ * a 2 := by
                    simp_rw [← Finset.mul_sum, hwt_sum 2]
                _ = ∑ p₀ : Fin 4, ∑ q₀ : Fin 4, wt 0 p₀ q₀ * a 1 * a 2 := by
                    refine Finset.sum_congr rfl fun p₀ _ => Finset.sum_congr rfl fun q₀ _ => ?_
                    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hwt_sum 1]
                _ = a 0 * a 1 * a 2 := by
                    have h0 : ∑ p₀ : Fin 4, ∑ q₀ : Fin 4, wt 0 p₀ q₀ * a 1 * a 2 =
                        (∑ p₀ : Fin 4, ∑ q₀ : Fin 4, wt 0 p₀ q₀) * a 1 * a 2 := by
                      calc ∑ p₀ : Fin 4, ∑ q₀ : Fin 4, wt 0 p₀ q₀ * a 1 * a 2
                          = (∑ p₀ : Fin 4, ∑ q₀ : Fin 4, wt 0 p₀ q₀ * a 1) * a 2 := by simp_rw [← Finset.sum_mul]
                        _ = (∑ p₀ : Fin 4, ∑ q₀ : Fin 4, wt 0 p₀ q₀) * a 1 * a 2 := by simp_rw [← Finset.sum_mul]
                    rw [h0, hwt_sum 0]
    -- AM–GM gives `a 0 * a 1 * a 2 ≤ 1 / 27`, so `|M_mat.det|⁻¹ = |Minv.det| ≤ 1/27`, hence `|M_mat.det| ≥ 27`,
    -- and `vol(T) = |M_mat.det| / 6 ≥ 27 / 6 = 9 / 2`!
    have hamgm : a 0 * a 1 * a 2 ≤ 1 / 27 := by
      have h1 := Real.geom_mean_le_arith_mean3_weighted
        (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (by norm_num : (0 : ℝ) ≤ 1 / 3) (ha_nn 0) (ha_nn 1) (ha_nn 2) (by norm_num)
      have hpow := pow_le_pow_left₀ (by positivity) h1 3
      have hlhs : (a 0 ^ (1 / 3 : ℝ) * a 1 ^ (1 / 3 : ℝ) * a 2 ^ (1 / 3 : ℝ)) ^ 3 = a 0 * a 1 * a 2 := by
        rw [mul_pow, mul_pow]
        have hr : ∀ z : ℝ, 0 ≤ z → (z ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = z := fun z hz => by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hz]; norm_num
        rw [hr _ (ha_nn 0), hr _ (ha_nn 1), hr _ (ha_nn 2)]
      rw [hlhs] at hpow
      have hle13 : (1 / 3 : ℝ) * a 0 + (1 / 3 : ℝ) * a 1 + (1 / 3 : ℝ) * a 2 ≤ 1 / 3 := by linarith
      calc a 0 * a 1 * a 2 ≤ ((1 / 3 : ℝ) * a 0 + (1 / 3 : ℝ) * a 1 + (1 / 3 : ℝ) * a 2) ^ 3 := hpow
        _ ≤ (1 / 3 : ℝ) ^ 3 := pow_le_pow_left₀ (by nlinarith [ha_nn 0, ha_nn 1, ha_nn 2]) hle13 3
        _ = 1 / 27 := by norm_num
    rw [hN_det, abs_neg, hMinv_det, abs_inv] at hdet_le_a
    have hinv_le : |M_mat.det|⁻¹ ≤ 1 / 27 := hdet_le_a.trans hamgm
    have hdet_ge27 : 27 ≤ |M_mat.det| := by
      have hpos : 0 < |M_mat.det| := abs_pos.mpr hMdet
      have := (inv_le_iff_one_le_mul₀ hpos).mp hinv_le
      linarith
    rw [volume_convexHull_fin4]
    dsimp only [M_mat] at hdet_ge27
    linarith
  exact le_antisymm hle hge

end

end EnclosingTetrahedron
