import QuasiRiemannHypothesis.GaussAndJacobi

/-!
# Cubic Jacobi Sum Evaluation `J(χ_p², χ_p²) = -p` and Prime Gauss–Jacobi Identities

This module completes the prime-modulus Gauss–Jacobi identities from Appendix A.1 of
*"The Quasi-Riemann Hypothesis"* (`paper2.tex`, lines 2709–2772):

* `norm_gammaPrime_eq_one`: `‖γ_j(p)‖ = 1` for every good prime `p` and `6 ∤ j`.
* `jacobi_cubic_eq_neg_prime`: `J(χ_p², χ_p²) = -p`.
* `gammaPrime_two_cube`: `γ_2(p)³ = -α(p)`.
* `gammaPrime_one_mul_two`: `γ_1(p) γ_2(p) = -α(p) G(p)` where `G(p) = conj(χ_p(4)) γ_3(p)`.
-/

noncomputable section

open Complex Real Finset
open scoped Classical

namespace QuasiRiemannHypothesis
namespace EisensteinInt

/-- Complex conjugation of `chiPowMod p j x` is `chiPowMod p (-j) x`. -/
lemma conj_chiPowMod {p : EisensteinInt} (hp : IsGoodPrime p) (j : ℤ) (x : QuotMod p) :
    starRingEnd ℂ (chiPowMod p j x) = chiPowMod p (-j) x := by
  rcases Ideal.Quotient.mk_surjective x with ⟨u, rfl⟩
  rw [chiPowMod_mk hp, chiPowMod_mk hp]
  by_cases hu : p ∣ u
  · simp [hu]
  · simp only [hu, ↓reduceIte]
    have hnorm : ‖(sexticSym u p) ^ (j % 6).toNat‖ = 1 := by
      rw [norm_pow, norm_sexticSym_of_not_dvd hp hu, one_pow]
    have hmul1 : (sexticSym u p) ^ (j % 6).toNat *
        starRingEnd ℂ ((sexticSym u p) ^ (j % 6).toNat) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; simp
    have hmul2 : (sexticSym u p) ^ (j % 6).toNat *
        (sexticSym u p) ^ ((-j) % 6).toNat = 1 := by
      have h := chiPowMod_add_exp hp j (-j) (mkMod p u)
      rw [add_neg_cancel, chiPowMod_mk hp, chiPowMod_mk hp, chiPowMod_mk hp] at h
      simp [hu] at h
      exact h.symm
    have hne : (sexticSym u p) ^ (j % 6).toNat ≠ 0 := by
      intro h; rw [h, zero_mul] at hmul1; exact zero_ne_one hmul1
    exact mul_left_cancel₀ hne (hmul1.trans hmul2.symm)

/-- `conj(g(χ_p^j)) = χ_p^j(-1) * g(χ_p^{-j})`. -/
lemma conj_gaussSumPrime {p : EisensteinInt} (hp : IsGoodPrime p) (j : ℤ) :
    starRingEnd ℂ (gaussSumPrime j p) = chiPowMod p j (-1) * gaussSumPrime (-j) p := by
  letI : Fintype (QuotMod p) := @Fintype.ofFinite _ (finite_quotMod hp.ne_zero)
  simp only [gaussSumPrime, dif_pos hp, map_sum, map_mul, conj_chiPowMod hp, conj_eMod]
  rw [Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.neg (QuotMod p)) _ _ fun x => ?_).symm
  change chiPowMod p j (-1) * (chiPowMod p (-j) x * eMod p x) =
    chiPowMod p (-j) (-x) * eMod p (-(-x))
  rw [neg_neg, show -x = (-1 : QuotMod p) * x by ring, chiPowMod_mul hp]
  have heq : chiPowMod p (-j) (-1) = chiPowMod p j (-1) := by
    have hsq : chiPowMod p j (-1) * chiPowMod p j (-1) = 1 := by
      rw [← chiPowMod_mul hp, show (-1 : QuotMod p) * (-1) = 1 by ring, ← map_one (mkMod p)]
      have h1' : ¬ p ∣ 1 := fun h => hp.2.1.not_unit (isUnit_of_dvd_one h)
      rw [chiPowMod_mk hp, if_neg h1', sexticSym_one hp, one_pow]
    have hinv : chiPowMod p j (-1) * chiPowMod p (-j) (-1) = 1 := by
      rw [← chiPowMod_add_exp hp, add_neg_cancel, ← map_one (mkMod p), ← map_neg]
      have h1' : ¬ p ∣ (-1 : EisensteinInt) := fun h =>
        hp.2.1.not_unit (isUnit_of_dvd_unit h isUnit_one.neg)
      rw [chiPowMod_mk hp, if_neg h1']; simp
    have hne : chiPowMod p j (-1) ≠ 0 := by
      intro h; rw [h, zero_mul] at hsq; exact zero_ne_one hsq
    exact mul_left_cancel₀ hne (hinv.trans hsq.symm)
  rw [heq]; ring

/-- Every non-trivial prime normalized Gauss sum has modulus `1`: `‖γ_j(p)‖ = 1` for `6 ∤ j`. -/
theorem norm_gammaPrime_eq_one {p : EisensteinInt} (hp : IsGoodPrime p) {j : ℤ} (hj : j % 6 ≠ 0) :
    ‖gammaPrime j p‖ = 1 := by
  have hprod : gaussSumPrime j p * starRingEnd ℂ (gaussSumPrime j p) = (normNat p : ℂ) := by
    rw [conj_gaussSumPrime hp, ← mul_assoc, mul_comm (gaussSumPrime j p) (chiPowMod p j (-1)),
      mul_assoc, gaussSumPrime_mul_neg hp hj]
    have hsq : chiPowMod p j (-1) * chiPowMod p j (-1) = 1 := by
      rw [← chiPowMod_mul hp, show (-1 : QuotMod p) * (-1) = 1 by ring, ← map_one (mkMod p)]
      have h1' : ¬ p ∣ 1 := fun h => hp.2.1.not_unit (isUnit_of_dvd_one h)
      rw [chiPowMod_mk hp, if_neg h1', sexticSym_one hp, one_pow]
    calc chiPowMod p j (-1) * ((normNat p : ℂ) * chiPowMod p j (-1))
        = (normNat p : ℂ) * (chiPowMod p j (-1) * chiPowMod p j (-1)) := by ring
      _ = (normNat p : ℂ) := by rw [hsq, mul_one]
  have hnsq : ‖gaussSumPrime j p‖ ^ 2 = (normNat p : ℝ) := by
    have hre := congrArg Complex.re hprod
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.natCast_re] at hre
    exact hre
  have hnorm_g : ‖gaussSumPrime j p‖ = Real.sqrt (normNat p) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnsq]
  unfold gammaPrime
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hnorm_g]
  exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (normNat_pos hp.ne_zero)))

lemma gammaPrime_ne_zero {p : EisensteinInt} (hp : IsGoodPrime p) {j : ℤ} (hj : j % 6 ≠ 0) :
    gammaPrime j p ≠ 0 := by
  intro h; have := norm_gammaPrime_eq_one hp hj; rw [h, norm_zero] at this; norm_num at this

/-- Normalized Gauss–Jacobi identity: `γ_{j₁}(p) γ_{j₂}(p) = (J(j₁, j₂) / √N(p)) * γ_{j₁+j₂}(p)`. -/
theorem gammaPrime_mul_gammaPrime {p : EisensteinInt} (hp : IsGoodPrime p)
    {j₁ j₂ : ℤ} (h12 : (j₁ + j₂) % 6 ≠ 0) :
    gammaPrime j₁ p * gammaPrime j₂ p =
      (jacobiSum j₁ j₂ p / (Real.sqrt (normNat p) : ℂ)) * gammaPrime (j₁ + j₂) p := by
  unfold gammaPrime
  have h := gaussSumPrime_mul_gaussSumPrime hp h12
  calc (Real.sqrt (normNat p) : ℂ)⁻¹ * gaussSumPrime j₁ p *
        ((Real.sqrt (normNat p) : ℂ)⁻¹ * gaussSumPrime j₂ p)
      = (Real.sqrt (normNat p) : ℂ)⁻¹ * (Real.sqrt (normNat p) : ℂ)⁻¹ *
        (gaussSumPrime j₁ p * gaussSumPrime j₂ p) := by ring
    _ = (Real.sqrt (normNat p) : ℂ)⁻¹ * (Real.sqrt (normNat p) : ℂ)⁻¹ *
        (jacobiSum j₁ j₂ p * gaussSumPrime (j₁ + j₂) p) := by rw [h]
    _ = (jacobiSum j₁ j₂ p / (Real.sqrt (normNat p) : ℂ)) *
        ((Real.sqrt (normNat p) : ℂ)⁻¹ * gaussSumPrime (j₁ + j₂) p) := by
        rw [div_eq_mul_inv]; ring

/-- Power sum in a finite field: `∑_{x ∈ F} x^k = 0` when `0 < k < |F| - 1`. -/
lemma sum_pow_eq_zero_of_lt_card_sub_one {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hk0 : 0 < k) (hk : k < Fintype.card F - 1) :
    ∑ x : F, x ^ k = 0 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  have hgk_ne : (g : F) ^ k ≠ 1 := by
    intro h
    have hunit : g ^ k = 1 := Units.ext h
    have hdvd : orderOf g ∣ k := orderOf_dvd_of_pow_eq_one hunit
    have hle := Nat.le_of_dvd hk0 hdvd
    omega
  set S := ∑ x : F, x ^ k
  have hshift : (g : F) ^ k * S = S := by
    rw [Finset.mul_sum]
    calc ∑ x : F, (g : F) ^ k * x ^ k
        = ∑ x : F, ((g : F) * x) ^ k := Finset.sum_congr rfl fun x _ => (mul_pow _ _ _).symm
      _ = ∑ x : F, x ^ k := Fintype.sum_equiv (Equiv.mulLeft₀ (g : F) g.ne_zero) _ _ (fun _ => rfl)
  exact (mul_eq_zero.mp (show ((g : F) ^ k - 1) * S = 0 by linear_combination hshift)).resolve_left
    (sub_ne_zero.mpr hgk_ne)

/-- The Eisenstein-integer representative of `χ_p²(x)` (taking values in `{0, 1, ω, ω²}`). -/
def cubicCharInt (p : EisensteinInt) (x : QuotMod p) : EisensteinInt :=
  if hp : IsGoodPrime p then
    Quotient.liftOn' x (fun u =>
      if hu : ¬ p ∣ u then (existsUnique_sextic_root hp hu).choose ^ 2 else 0) (fun u v huv => by
      have hdvd : p ∣ (u - v) := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Quotient.sound' huv))
      have hiff : p ∣ u ↔ p ∣ v := by
        constructor
        · intro hu; simpa [sub_sub_cancel] using dvd_sub hu hdvd
        · intro hv; simpa [add_sub_cancel] using dvd_add hv hdvd
      by_cases hu : p ∣ u
      · simp [hu, hiff.mp hu]
      · have hv : ¬ p ∣ v := mt hiff.mpr hu
        simp only [hu, hv, not_false_eq_true, ↓reduceDIte]
        have heq : mkMod p u = mkMod p v := mkMod_eq_iff.mpr hdvd
        have h1 := (existsUnique_sextic_root hp hu).choose_spec.1
        have hch : (existsUnique_sextic_root hp hu).choose = (existsUnique_sextic_root hp hv).choose :=
          (existsUnique_sextic_root hp hv).choose_spec.2 _ ⟨h1.1, by rw [← heq]; exact h1.2⟩
        rw [hch])
  else 0

lemma cubicCharInt_mk {p : EisensteinInt} (hp : IsGoodPrime p) (u : EisensteinInt) :
    cubicCharInt p (mkMod p u) =
      if hu : ¬ p ∣ u then (existsUnique_sextic_root hp hu).choose ^ 2 else 0 := by
  simp only [cubicCharInt, dif_pos hp]; rfl

lemma toComplex_cubicCharInt {p : EisensteinInt} (hp : IsGoodPrime p) (x : QuotMod p) :
    toComplex (cubicCharInt p x) = chiPowMod p 2 x := by
  rcases Ideal.Quotient.mk_surjective x with ⟨u, rfl⟩
  rw [cubicCharInt_mk hp, chiPowMod_mk hp]
  by_cases hu : p ∣ u
  · simp [hu]
  · simp only [hu, not_false_eq_true, ↓reduceDIte, ↓reduceIte, map_pow, sexticSym, dif_pos hp]
    rfl

lemma mkMod_cubicCharInt {p : EisensteinInt} (hp : IsGoodPrime p) (x : QuotMod p) :
    mkMod p (cubicCharInt p x) = x ^ ((normNat p - 1) / 3) := by
  rcases Ideal.Quotient.mk_surjective x with ⟨u, rfl⟩
  rw [cubicCharInt_mk hp]
  have h6 := six_dvd_normNat_sub_one hp
  have h2le : 2 ≤ normNat p := by have := normNat_pos hp.ne_zero; have := hp.normNat_ne_small.1; omega
  have hdiv : (normNat p - 1) / 3 = (normNat p - 1) / 6 * 2 := by omega
  have hpos : 0 < (normNat p - 1) / 3 := by omega
  by_cases hu : p ∣ u
  · simp only [hu, not_true_eq_false, ↓reduceDIte, map_zero]
    rw [mkMod_eq_zero_iff.mpr hu, zero_pow hpos.ne']
  · simp only [hu, not_false_eq_true, ↓reduceDIte, map_pow]
    rw [(existsUnique_sextic_root hp hu).choose_spec.1.2, ← pow_mul, hdiv]

/-- Every nonzero `cubicCharInt p x` is `1`, `ω`, or `ω²`. -/
lemma cubicCharInt_mem_roots3 {p : EisensteinInt} (hp : IsGoodPrime p) {x : QuotMod p} (hx : x ≠ 0) :
    cubicCharInt p x = 1 ∨ cubicCharInt p x = omega ∨ cubicCharInt p x = omega ^ 2 := by
  rcases Ideal.Quotient.mk_surjective x with ⟨u, rfl⟩
  have hu : ¬ p ∣ u := mt mkMod_eq_zero_iff.mpr hx
  rw [cubicCharInt_mk hp, dif_pos hu]
  have hmem := (existsUnique_sextic_root hp hu).choose_spec.1.1
  have hsq_mem : ∀ z ∈ units6, z ^ 2 = 1 ∨ z ^ 2 = omega ∨ z ^ 2 = omega ^ 2 := by
    intro z hz
    simp only [units6, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact hsq_mem _ hmem

/-- **Evaluation of the cubic Jacobi sum** (`paper2.tex`, Appendix A.1, lines 2729–2762):
`J(χ_p², χ_p²) = -p` for every good primary prime `p`. -/
theorem jacobi_cubic_eq_neg_prime {p : EisensteinInt} (hp : IsGoodPrime p) :
    jacobiSum 2 2 p = -toComplex p := by
  letI : Fintype (QuotMod p) := @Fintype.ofFinite _ (finite_quotMod hp.ne_zero)
  letI : Field (QuotMod p) := fieldQuotModOfPrime hp.2.1
  let J : EisensteinInt := ∑ x : QuotMod p, cubicCharInt p x * cubicCharInt p (1 - x)
  have hJ_toC : toComplex J = jacobiSum 2 2 p := by
    simp only [J, jacobiSum, dif_pos hp, map_sum, map_mul, toComplex_cubicCharInt hp]
  -- Step 1: normNat J = normNat p.
  have hJ_norm : normNat J = normNat p := by
    have hgj := gammaPrime_mul_gammaPrime hp (j₁ := 2) (j₂ := 2) (by norm_num)
    have hnorm_lhs : ‖gammaPrime 2 p * gammaPrime 2 p‖ = 1 := by
      rw [norm_mul, norm_gammaPrime_eq_one hp (by norm_num), one_mul]
    have hnorm_rhs : ‖gammaPrime (2 + 2) p‖ = 1 := norm_gammaPrime_eq_one hp (by norm_num)
    have hnorm_J : ‖jacobiSum 2 2 p‖ = Real.sqrt (normNat p) := by
      have h1 := congrArg norm hgj
      rw [hnorm_lhs, norm_mul, norm_div, hnorm_rhs, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h1
      have hpos : 0 < Real.sqrt (normNat p) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (normNat_pos hp.ne_zero))
      exact (div_eq_one_iff_eq hpos.ne').mp h1.symm
    have hsq : (normNat J : ℝ) = (normNat p : ℝ) := by
      rw [← normSq_toComplex, hJ_toC, Complex.normSq_eq_norm_sq, hnorm_J,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    exact Nat.cast_injective hsq
  -- Step 2: p ∣ J (reducing modulo p via binomial expansion).
  have hp_dvd_J : p ∣ J := by
    rw [← mkMod_eq_zero_iff]
    simp only [J, map_sum, map_mul, mkMod_cubicCharInt hp]
    set m : ℕ := (normNat p - 1) / 3
    have h6 := six_dvd_normNat_sub_one hp
    have h2le : 2 ≤ normNat p := by have := normNat_pos hp.ne_zero; have := hp.normNat_ne_small.1; omega
    have hm_pos : 0 < m := by omega
    have hcard : Fintype.card (QuotMod p) = normNat p := by
      rw [← Nat.card_eq_fintype_card, natCard_quotMod_eq_normNat hp.ne_zero]
    have h2m_lt : 2 * m < Fintype.card (QuotMod p) - 1 := by omega
    calc ∑ x : QuotMod p, x ^ m * (1 - x) ^ m
        = ∑ x : QuotMod p, ∑ l ∈ Finset.range (m + 1),
            ((-1 : QuotMod p) ^ l * (Nat.choose m l : QuotMod p)) * x ^ (m + l) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [show (1 - x : QuotMod p) = -x + 1 by ring, add_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [one_pow, mul_one, show (-x : QuotMod p) ^ l = (-1 : QuotMod p) ^ l * x ^ l by
            rw [← mul_pow]; ring, pow_add]
          ring
      _ = ∑ l ∈ Finset.range (m + 1),
            ((-1 : QuotMod p) ^ l * (Nat.choose m l : QuotMod p)) * ∑ x : QuotMod p, x ^ (m + l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
      _ = 0 := by
          refine Finset.sum_eq_zero fun l hl => ?_
          rw [mem_range] at hl
          rw [sum_pow_eq_zero_of_lt_card_sub_one (by omega) (by omega), mul_zero]
  -- Step 3: J = u * p for some u ∈ units6.
  rcases hp_dvd_J with ⟨u, hu⟩
  have hu_unit : u ∈ units6 := by
    rw [mem_units6_iff, isUnit_iff_normNat_eq_one]
    have hmul : normNat p * normNat u = normNat p := by rw [← normNat_mul, ← hu, hJ_norm]
    exact Nat.eq_of_mul_eq_mul_left (normNat_pos hp.ne_zero) (by simpa using hmul)
  -- Step 4: J ≡ -1 (mod 3).
  have hJ_mod3 : (3 : EisensteinInt) ∣ (J + 1) := by
    let S := (Finset.univ : Finset (QuotMod p)).filter (fun x => x ≠ 0 ∧ x ≠ 1)
    have hJ_S : J = ∑ x ∈ S, cubicCharInt p x * cubicCharInt p (1 - x) := by
      dsimp only [J]
      rw [← Finset.sum_subset (filter_subset (fun x : QuotMod p => x ≠ 0 ∧ x ≠ 1) Finset.univ)]
      intro x _ hnot
      simp only [mem_filter, mem_univ, true_and, not_and_or, not_ne_iff] at hnot
      rcases hnot with rfl | rfl
      · rw [← map_zero (mkMod p), cubicCharInt_mk hp]; simp
      · rw [sub_self, ← map_zero (mkMod p), cubicCharInt_mk hp]; simp
    -- For each x ∈ S, write cubicCharInt p x * cubicCharInt p (1 - x) = omega ^ (idx x) with idx x ∈ {0, 1, 2}.
    let idx : QuotMod p → ℕ := fun x =>
      let v := cubicCharInt p x * cubicCharInt p (1 - x)
      if v = 1 then 0 else if v = omega then 1 else 2
    have hv_eq : ∀ x ∈ S, cubicCharInt p x * cubicCharInt p (1 - x) = omega ^ (idx x) := by
      intro x hx
      simp only [S, mem_filter, mem_univ, true_and] at hx
      have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.symm
      have hr1 := cubicCharInt_mem_roots3 hp hx.1
      have hr2 := cubicCharInt_mem_roots3 hp h1x
      have hprod_mem : cubicCharInt p x * cubicCharInt p (1 - x) = 1 ∨
          cubicCharInt p x * cubicCharInt p (1 - x) = omega ∨
          cubicCharInt p x * cubicCharInt p (1 - x) = omega ^ 2 := by
        rcases hr1 with h1 | h1 | h1 <;> rcases hr2 with h2 | h2 | h2 <;>
          rw [h1, h2] <;> decide
      dsimp only [idx]
      rcases hprod_mem with h | h | h
      · rw [h]; simp
      · rw [h]; have hne : omega ≠ 1 := by decide
        simp [hne]
      · rw [h]; have hne1 : omega ^ 2 ≠ 1 := by decide
        have hne2 : omega ^ 2 ≠ omega := by decide
        simp [hne1, hne2]
    -- Product over x ∈ S of x * (1 - x) is 1 in QuotMod p.
    have hprod_S : ∏ x ∈ S, (x * (1 - x)) = 1 := by
      rw [Finset.prod_mul_distrib]
      have hperm : ∏ x ∈ S, (1 - x) = ∏ x ∈ S, x := by
        refine Finset.prod_bij (fun x _ => 1 - x) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [S, mem_filter, mem_univ, true_and] at hx ⊢
          exact ⟨sub_ne_zero.mpr hx.2.symm, fun h => hx.1 (by linear_combination -h)⟩
        · intro x₁ _ x₂ _ h; linear_combination -h
        · intro y hy
          simp only [S, mem_filter, mem_univ, true_and] at hy
          refine ⟨1 - y, ?_, by ring⟩
          simp only [S, mem_filter, mem_univ, true_and]
          exact ⟨sub_ne_zero.mpr hy.2.symm, fun h => hy.1 (by linear_combination -h)⟩
        · intro _ _; rfl
      rw [hperm, ← sq]
      -- (∏_{x ∈ S} x)^2 = 1 because x ↦ x⁻¹ pairs elements of S with their inverses.
      have hinv : ∏ x ∈ S, x = ∏ x ∈ S, x⁻¹ := by
        refine Finset.prod_bij (fun x _ => x⁻¹) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [S, mem_filter, mem_univ, true_and] at hx ⊢
          exact ⟨inv_ne_zero hx.1, fun h => hx.2 (by simpa using congrArg Inv.inv h)⟩
        · intro x₁ _ x₂ _ h; exact inv_injective h
        · intro y hy
          simp only [S, mem_filter, mem_univ, true_and] at hy
          refine ⟨y⁻¹, ?_, inv_inv y⟩
          simp only [S, mem_filter, mem_univ, true_and]
          exact ⟨inv_ne_zero hy.1, fun h => hy.2 (by simpa using congrArg Inv.inv h)⟩
        · intro x _; exact (inv_inv x).symm
      calc (∏ x ∈ S, x) ^ 2 = (∏ x ∈ S, x) * (∏ x ∈ S, x⁻¹) := by rw [sq, ← hinv]
        _ = ∏ x ∈ S, (x * x⁻¹) := (Finset.prod_mul_distrib).symm
        _ = ∏ x ∈ S, (1 : QuotMod p) := by
            refine Finset.prod_congr rfl fun x hx => ?_
            exact mul_inv_cancel₀ (mem_filter.mp hx).2.1
        _ = 1 := Finset.prod_const_one
    -- Hence ω^(∑_{x ∈ S} idx x) = 1 in QuotMod p, so 3 ∣ ∑_{x ∈ S} idx x.
    have hsum_dvd3 : 3 ∣ ∑ x ∈ S, idx x := by
      have hmk : mkMod p (omega ^ (∑ x ∈ S, idx x)) = 1 := by
        calc mkMod p (omega ^ (∑ x ∈ S, idx x))
            = mkMod p (∏ x ∈ S, omega ^ (idx x)) := by rw [Finset.prod_pow_eq_pow_sum]
          _ = ∏ x ∈ S, mkMod p (cubicCharInt p x * cubicCharInt p (1 - x)) := by
              rw [map_prod]
              refine Finset.prod_congr rfl fun x hx => by rw [hv_eq x hx]
          _ = ∏ x ∈ S, (x * (1 - x)) ^ ((normNat p - 1) / 3) := by
              refine Finset.prod_congr rfl fun x _ => ?_
              rw [map_mul, mkMod_cubicCharInt hp, mkMod_cubicCharInt hp, mul_pow]
          _ = (∏ x ∈ S, (x * (1 - x))) ^ ((normNat p - 1) / 3) := Finset.prod_pow _ _ _
          _ = 1 := by rw [hprod_S, one_pow]
      -- Since ω^3 = 1, ω^(∑ idx) = ω^((∑ idx) % 3); injectivity of mkMod p on units6 gives (∑ idx) % 3 = 0.
      have hmod : omega ^ (∑ x ∈ S, idx x) = omega ^ ((∑ x ∈ S, idx x) % 3) := by
        conv_lhs => rw [← Nat.div_add_mod (∑ x ∈ S, idx x) 3]
        rw [pow_add, pow_mul, omega_cube, one_pow, one_mul]
      rw [hmod] at hmk
      have hlt : (∑ x ∈ S, idx x) % 3 < 3 := Nat.mod_lt _ (by norm_num)
      have h0 : (∑ x ∈ S, idx x) % 3 = 0 := by
        interval_cases h : (∑ x ∈ S, idx x) % 3
        · rfl
        · exfalso
          rw [pow_one] at hmk
          have := mkMod_injOn_units6 hp (by simp [units6]) (by simp [units6]) (hmk.trans (map_one _).symm)
          exact (by decide : omega ≠ 1) this
        · exfalso
          have := mkMod_injOn_units6 hp (by simp [units6]) (by simp [units6]) (hmk.trans (map_one _).symm)
          exact (by decide : omega ^ 2 ≠ 1) this
      exact Nat.dvd_of_mod_eq_zero h0
    -- For k ∈ {0, 1, 2}, 3 ∣ (ω^k - 1 - (ω - 1) * k) (actually (ω - 1)^2 = -3 * ω!).
    have hstep : ∀ k : ℕ, k ≤ 2 → (3 : EisensteinInt) ∣ (omega ^ k - 1 - (omega - 1) * (k : EisensteinInt)) := by
      intro k hk
      interval_cases k
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
      · refine ⟨-omega, ?_⟩
        ext <;> simp [sq, omega]
    have hsum_cong : (3 : EisensteinInt) ∣
        (J - (S.card : EisensteinInt) - (omega - 1) * ((∑ x ∈ S, idx x : ℕ) : EisensteinInt)) := by
      have heq : J - (S.card : EisensteinInt) - (omega - 1) * ((∑ x ∈ S, idx x : ℕ) : EisensteinInt) =
          ∑ x ∈ S, (omega ^ (idx x) - 1 - (omega - 1) * (idx x : EisensteinInt)) := by
        rw [hJ_S, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_one, ← Finset.mul_sum, Nat.cast_sum]
        congr 1
        congr 1
        exact Finset.sum_congr rfl fun x hx => hv_eq x hx
      rw [heq]
      refine Finset.dvd_sum fun x _ => hstep (idx x) ?_
      dsimp only [idx]; split_ifs <;> omega
    have hcard_S : S.card = normNat p - 2 := by
      have h01 : (0 : QuotMod p) ≠ 1 := zero_ne_one
      have hS_eq : S = (Finset.univ.erase (0 : QuotMod p)).erase 1 := by
        ext x; simp [S, and_comm]
      rw [hS_eq, Finset.card_erase_of_mem (mem_erase.mpr ⟨h01.symm, mem_univ _⟩),
        Finset.card_erase_of_mem (mem_univ _), Finset.card_univ,
        ← Nat.card_eq_fintype_card, natCard_quotMod_eq_normNat hp.ne_zero]
      omega
    have hcard_cong : (3 : EisensteinInt) ∣ ((S.card : EisensteinInt) + 1) := by
      have h6 := six_dvd_normNat_sub_one hp
      have h2le : 2 ≤ normNat p := by have := normNat_pos hp.ne_zero; have := hp.normNat_ne_small.1; omega
      have h3dvd : 3 ∣ (S.card + 1) := by rw [hcard_S]; omega
      rcases h3dvd with ⟨t, ht⟩
      refine ⟨(t : EisensteinInt), ?_⟩
      have hcast : ((S.card + 1 : ℕ) : EisensteinInt) = ((3 * t : ℕ) : EisensteinInt) :=
        congrArg Nat.cast ht
      simpa [Nat.cast_add, Nat.cast_mul] using hcast
    have hidx_cong : (3 : EisensteinInt) ∣ ((omega - 1) * ((∑ x ∈ S, idx x : ℕ) : EisensteinInt)) := by
      rcases hsum_dvd3 with ⟨t, ht⟩
      refine ⟨(omega - 1) * (t : EisensteinInt), ?_⟩
      rw [ht, Nat.cast_mul]; ring
    have hadd := dvd_add (dvd_add hsum_cong hcard_cong) hidx_cong
    have heq_add : J + 1 = (J - (S.card : EisensteinInt) -
        (omega - 1) * ((∑ x ∈ S, idx x : ℕ) : EisensteinInt)) +
        ((S.card : EisensteinInt) + 1) +
        (omega - 1) * ((∑ x ∈ S, idx x : ℕ) : EisensteinInt) := by ring
    rw [heq_add]
    exact hadd
  -- Step 5: Determine u = -1 from 3 ∣ (u * p + 1) and 3 ∣ (p - 1).
  have hu_neg1 : u = -1 := by
    have h3u : (3 : EisensteinInt) ∣ (u + 1) := by
      have hp1 : (3 : EisensteinInt) ∣ (p - 1) := hp.1
      have h1 : u + 1 = (J + 1) - u * (p - 1) := by rw [hu]; ring
      rw [h1]
      exact dvd_sub hJ_mod3 (dvd_mul_of_dvd_right hp1 u)
    simp only [units6, mem_insert, mem_singleton] at hu_unit
    rcases hu_unit with rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; rcases h3u with ⟨k, hk⟩; have := congrArg a hk; simp at this; omega
    · rfl
    · exfalso; rcases h3u with ⟨k, hk⟩; have := congrArg b hk; simp [omega] at this; omega
    · exfalso; rcases h3u with ⟨k, hk⟩; have := congrArg b hk; simp [omega] at this; omega
    · exfalso; rcases h3u with ⟨k, hk⟩; have := congrArg b hk; simp [sq, omega] at this; omega
    · exfalso; rcases h3u with ⟨k, hk⟩; have := congrArg b hk; simp [sq, omega] at this; omega
  rw [← hJ_toC, hu, hu_neg1, mul_neg_one, map_neg]

/-- `γ_2(p)³ = -α(p)` for every good primary prime `p` (`paper2.tex` \eqref{eq:gj}, prime case). -/
theorem gammaPrime_two_cube {p : EisensteinInt} (hp : IsGoodPrime p) :
    (gammaPrime 2 p) ^ 3 = -alpha p := by
  have hgj := gammaPrime_mul_gammaPrime hp (j₁ := 2) (j₂ := 2) (by norm_num)
  have h4 : gammaPrime 2 p * gammaPrime 4 p = 1 := by
    have h := gammaPrime_mul_neg hp (j := 2) (by norm_num)
    have heq4 : gammaPrime (-2) p = gammaPrime 4 p := by
      simp only [gammaPrime, gaussSumPrime, dif_pos hp]
      congr 1
    rw [heq4] at h
    have hneg1 : chiPowMod p 2 (-1) = 1 := by
      rw [← map_one (mkMod p), ← map_neg, chiPowMod_mk hp]
      have h1' : ¬ p ∣ (-1 : EisensteinInt) := fun h =>
        hp.2.1.not_unit (isUnit_of_dvd_unit h isUnit_one.neg)
      rw [if_neg h1']
      have hsq : (sexticSym (-1) p) ^ 2 = 1 := by
        rw [sq, ← sexticSym_mul hp, show (-1 : EisensteinInt) * (-1) = 1 by ring, sexticSym_one hp]
      simpa using hsq
    rwa [hneg1] at h
  have hcube : (gammaPrime 2 p) ^ 3 = jacobiSum 2 2 p / (Real.sqrt (normNat p) : ℂ) := by
    calc (gammaPrime 2 p) ^ 3
        = (gammaPrime 2 p * gammaPrime 2 p) * gammaPrime 2 p := by ring
      _ = ((jacobiSum 2 2 p / (Real.sqrt (normNat p) : ℂ)) * gammaPrime 4 p) * gammaPrime 2 p := by
          rw [hgj]; norm_num
      _ = (jacobiSum 2 2 p / (Real.sqrt (normNat p) : ℂ)) * (gammaPrime 2 p * gammaPrime 4 p) := by ring
      _ = jacobiSum 2 2 p / (Real.sqrt (normNat p) : ℂ) := by rw [h4, mul_one]
  rw [hcube, jacobi_cubic_eq_neg_prime hp, neg_div, alpha]

/-- `γ_1(p) γ_2(p) = -α(p) * conj(χ_p(4)) * γ_3(p)` (`paper2.tex` \eqref{eq:gj}, prime case). -/
theorem gammaPrime_one_mul_two {p : EisensteinInt} (hp : IsGoodPrime p) :
    gammaPrime 1 p * gammaPrime 2 p =
      -alpha p * (starRingEnd ℂ (chi p 4) * gammaPrime 3 p) := by
  have h13 := gammaPrime_mul_gammaPrime hp (j₁ := 1) (j₂ := 3) (by norm_num)
  have h11 := gammaPrime_mul_gammaPrime hp (j₁ := 1) (j₂ := 1) (by norm_num)
  have hchi4 := chi_four_mul_jacobi hp
  have h24 : gammaPrime 2 p * gammaPrime 4 p = 1 := by
    have h := gammaPrime_mul_neg hp (j := 2) (by norm_num)
    have heq4 : gammaPrime (-2) p = gammaPrime 4 p := by
      simp only [gammaPrime, gaussSumPrime, dif_pos hp]
      congr 1
    rw [heq4] at h
    have hneg1 : chiPowMod p 2 (-1) = 1 := by
      rw [← map_one (mkMod p), ← map_neg, chiPowMod_mk hp]
      have h1' : ¬ p ∣ (-1 : EisensteinInt) := fun h =>
        hp.2.1.not_unit (isUnit_of_dvd_unit h isUnit_one.neg)
      rw [if_neg h1']
      have hsq : (sexticSym (-1) p) ^ 2 = 1 := by
        rw [sq, ← sexticSym_mul hp, show (-1 : EisensteinInt) * (-1) = 1 by ring, sexticSym_one hp]
      simpa using hsq
    rwa [hneg1] at h
  have h1ne : gammaPrime 1 p ≠ 0 := gammaPrime_ne_zero hp (by norm_num)
  have h4ne : gammaPrime 4 p ≠ 0 := gammaPrime_ne_zero hp (by norm_num)
  have h2ne : gammaPrime 2 p ≠ 0 := gammaPrime_ne_zero hp (by norm_num)
  have hchi4_conj : chi p 4 * starRingEnd ℂ (chi p 4) = 1 := by
    have h4ndvd : ¬ p ∣ (4 : EisensteinInt) := by
      intro h4; rw [show (4 : EisensteinInt) = 2 * 2 by ring] at h4
      exact (hp.2.1.dvd_or_dvd h4).elim hp.not_dvd_two hp.not_dvd_two
    rw [chi_prime hp, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_sexticSym_of_not_dvd hp h4ndvd]; simp
  -- From h13 and h11 + hchi4:
  -- γ_1 γ_3 / γ_4 = J(1, 3)/√N = χ_p(4) J(1, 1)/√N = χ_p(4) γ_1² / γ_2.
  have hrel : gammaPrime 1 p * gammaPrime 3 p * gammaPrime 2 p =
      chi p 4 * (gammaPrime 1 p * gammaPrime 1 p) * gammaPrime 4 p := by
    have h13' : gammaPrime 1 p * gammaPrime 3 p =
        (jacobiSum 1 3 p / (Real.sqrt (normNat p) : ℂ)) * gammaPrime 4 p := by
      simpa using h13
    have h11' : gammaPrime 1 p * gammaPrime 1 p =
        (jacobiSum 1 1 p / (Real.sqrt (normNat p) : ℂ)) * gammaPrime 2 p := by
      simpa using h11
    calc gammaPrime 1 p * gammaPrime 3 p * gammaPrime 2 p
        = (jacobiSum 1 3 p / (Real.sqrt (normNat p) : ℂ)) * gammaPrime 4 p * gammaPrime 2 p := by
          rw [h13']
      _ = (chi p 4 * jacobiSum 1 1 p / (Real.sqrt (normNat p) : ℂ)) * gammaPrime 4 p * gammaPrime 2 p := by
          rw [hchi4]
      _ = chi p 4 * ((jacobiSum 1 1 p / (Real.sqrt (normNat p) : ℂ)) * gammaPrime 2 p) * gammaPrime 4 p := by
          ring
      _ = chi p 4 * (gammaPrime 1 p * gammaPrime 1 p) * gammaPrime 4 p := by rw [← h11']
  -- Cancel γ_1, multiply by γ_2^2 and conj(χ_p(4)), and use γ_2 γ_4 = 1 and γ_2^3 = -α(p).
  have hcancel : gammaPrime 3 p * gammaPrime 2 p = chi p 4 * gammaPrime 1 p * gammaPrime 4 p := by
    apply mul_left_cancel₀ h1ne
    linear_combination hrel
  calc gammaPrime 1 p * gammaPrime 2 p
      = (starRingEnd ℂ (chi p 4) * chi p 4) * gammaPrime 1 p *
        (gammaPrime 4 p * gammaPrime 2 p) * gammaPrime 2 p := by
        rw [mul_comm (starRingEnd ℂ (chi p 4)), hchi4_conj, mul_comm (gammaPrime 4 p), h24]; ring
    _ = starRingEnd ℂ (chi p 4) * (chi p 4 * gammaPrime 1 p * gammaPrime 4 p) *
        (gammaPrime 2 p) ^ 2 := by ring
    _ = starRingEnd ℂ (chi p 4) * (gammaPrime 3 p * gammaPrime 2 p) * (gammaPrime 2 p) ^ 2 := by
        rw [← hcancel]
    _ = (gammaPrime 2 p) ^ 3 * (starRingEnd ℂ (chi p 4) * gammaPrime 3 p) := by ring
    _ = -alpha p * (starRingEnd ℂ (chi p 4) * gammaPrime 3 p) := by rw [gammaPrime_two_cube hp]

end EisensteinInt
end QuasiRiemannHypothesis
