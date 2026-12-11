import QuasiRiemannHypothesis.ResidueSymbols

/-!
# Normalized Gauss Sums and Gauss–Jacobi Identities on `ℤ[ω]`

This module implements the prime-modulus Gauss and Jacobi sum identities from
Appendix A.1 of *"The Quasi-Riemann Hypothesis"* (`paper2.tex`, lines 2692–2772):

* `alpha n`: the unit-modulus angular factor `n / |n|`.
* `eMod n`: the primitive additive character `x ↦ e(x / n)` on `𝒪 / (n)` with
  orthogonality `sum_eMod_eq`.
* `gaussSumRaw j n` and `gamma j n`: unnormalized and normalized Gauss sums `γ_j(n)`.
* `jacobiSum j₁ j₂ p`: Jacobi sum `J(χ_p^{j₁}, χ_p^{j₂})` on `𝒪 / (p)`.
* `gaussSumRaw_mul_gaussSumRaw`: Gauss–Jacobi relation `g(j₁) g(j₂) = J(j₁, j₂) g(j₁ + j₂)`.
* `gamma_mul_gamma_neg`: `γ_j(p) γ_{-j}(p) = χ_p(-1)^j` and `‖γ_j(p)‖ = 1` for `6 ∤ j`.
* `chi_four_mul_jacobi`: `χ_p(4) J(χ_p, χ_p) = J(χ_p, χ_p^3)`.
* `jacobi_cubic_eq_neg_prime`: `J(χ_p^2, χ_p^2) = -p`.
* `gamma_two_cube_prime`: `γ_2(p)^3 = -α(p)`.
* `gamma_one_mul_gamma_two_prime`: `γ_1(p) γ_2(p) = -α(p) G(p)`.
-/

noncomputable section

open Complex Real Finset
open scoped Classical

namespace QuasiRiemannHypothesis
namespace EisensteinInt

/-! ### Angular factor `α(n) = n / |n|` -/

/-- The angular factor `α(n) = n / |n| ∈ ℂ`. -/
def alpha (n : EisensteinInt) : ℂ :=
  toComplex n / (Real.sqrt (normNat n) : ℂ)

lemma alpha_one : alpha 1 = 1 := by simp [alpha]

lemma alpha_mul (a b : EisensteinInt) : alpha (a * b) = alpha a * alpha b := by
  unfold alpha
  rw [map_mul, normNat_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul]
  ring

lemma norm_alpha {n : EisensteinInt} (hn : n ≠ 0) : ‖alpha n‖ = 1 := by
  unfold alpha
  rw [norm_div, norm_toComplex, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact div_self (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (normNat_pos hn)))

/-! ### Additive character `eMod n` on `𝒪 / (n)` and orthogonality -/

/-- The additive character `e(x / n)` descended to `𝒪 / (n)`. -/
def eMod (n : EisensteinInt) (q : QuotMod n) : ℂ :=
  if hn : n = 0 then 1
  else
    Quotient.liftOn' q (fun x => eAdd (toComplex x / toComplex n)) (fun x y hxy => by
      have hdvd : n ∣ (x - y) := by
        have hmem : x - y ∈ Ideal.span ({n} : Set EisensteinInt) := by
          have : mkMod n x = mkMod n y := Quotient.sound' hxy
          exact Ideal.Quotient.eq.mp this
        exact Ideal.mem_span_singleton.mp hmem
      rcases hdvd with ⟨k, hk⟩
      have hdiv : toComplex x / toComplex n = toComplex y / toComplex n + toComplex k := by
        have hn0 : toComplex n ≠ 0 := by
          intro h; apply hn; exact toComplex_injective (by simpa using h)
        have hsub : toComplex x - toComplex y = toComplex n * toComplex k := by
          rw [← map_sub, ← map_mul, hk]
        field_simp [hn0]
        linear_combination hsub
      rw [hdiv, eAdd_add, eAdd_toComplex, mul_one])

lemma eMod_mk {n : EisensteinInt} (hn : n ≠ 0) (x : EisensteinInt) :
    eMod n (mkMod n x) = eAdd (toComplex x / toComplex n) := by
  simp only [eMod, dif_neg hn]; rfl

lemma eMod_zero (n : EisensteinInt) : eMod n 0 = 1 := by
  by_cases hn : n = 0
  · simp [eMod, hn]
  · change eMod n (mkMod n 0) = 1
    rw [eMod_mk hn, map_zero, zero_div, eAdd_zero]

lemma eMod_add (n : EisensteinInt) (a b : QuotMod n) :
    eMod n (a + b) = eMod n a * eMod n b := by
  by_cases hn : n = 0
  · simp [eMod, hn]
  · rcases Ideal.Quotient.mk_surjective a with ⟨x, rfl⟩
    rcases Ideal.Quotient.mk_surjective b with ⟨y, rfl⟩
    rw [← map_add, eMod_mk hn, eMod_mk hn, eMod_mk hn, map_add, add_div, eAdd_add]

lemma eMod_neg (n : EisensteinInt) (a : QuotMod n) :
    eMod n (-a) = (eMod n a)⁻¹ := by
  by_cases hn : n = 0
  · simp [eMod, hn]
  · rcases Ideal.Quotient.mk_surjective a with ⟨x, rfl⟩
    rw [← map_neg, eMod_mk hn, eMod_mk hn, map_neg, neg_div, eAdd_neg]

lemma norm_eMod (n : EisensteinInt) (a : QuotMod n) : ‖eMod n a‖ = 1 := by
  by_cases hn : n = 0
  · simp [eMod, hn]
  · rcases Ideal.Quotient.mk_surjective a with ⟨x, rfl⟩
    rw [eMod_mk hn, norm_eAdd]

lemma conj_eMod (n : EisensteinInt) (a : QuotMod n) :
    starRingEnd ℂ (eMod n a) = eMod n (-a) := by
  have hnorm : ‖eMod n a‖ = 1 := norm_eMod n a
  have hmul : eMod n a * starRingEnd ℂ (eMod n a) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; simp
  have hmul2 : eMod n a * eMod n (-a) = 1 := by
    rw [← eMod_add, add_neg_cancel, eMod_zero]
  have hne : eMod n a ≠ 0 := by intro h; rw [h, zero_mul] at hmul; exact zero_ne_one hmul
  exact mul_left_cancel₀ hne (hmul.trans hmul2.symm)

/-- If `eAdd z = 1` and `eAdd (omegaC * z) = 1`, then `z ∈ toComplex '' 𝒪`. -/
lemma mem_range_toComplex_of_eAdd_eq_one {z : ℂ} (h1 : eAdd z = 1) (h2 : eAdd (omegaC * z) = 1) :
    ∃ x : EisensteinInt, toComplex x = z := by
  have hsqrt : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  -- eAdd w = 1 iff 2 * w.im / √3 ∈ ℤ.
  have him_int : ∀ w : ℂ, eAdd w = 1 → ∃ k : ℤ, w.im = (k : ℝ) * Real.sqrt 3 / 2 := by
    intro w hw
    unfold eAdd at hw
    rw [Complex.exp_eq_one_iff] at hw
    rcases hw with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have him := congrArg Complex.im hk
    have h1' : (4 * (Real.pi : ℂ) * Complex.I * (w.im : ℂ) / (Real.sqrt 3 : ℂ)).im =
        4 * Real.pi * w.im / Real.sqrt 3 := by
      have : 4 * (Real.pi : ℂ) * Complex.I * (w.im : ℂ) / (Real.sqrt 3 : ℂ) =
          ((4 * Real.pi * w.im / Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this]; simp
    have h2' : ((k : ℂ) * (2 * Real.pi * Complex.I)).im = (k : ℝ) * (2 * Real.pi) := by
      have : (k : ℂ) * (2 * Real.pi * Complex.I) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this]; simp
    rw [h1', h2'] at him
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hsqrt] at him ⊢
    linarith
  obtain ⟨b, hb⟩ := him_int z h1
  obtain ⟨c, hc⟩ := him_int (omegaC * z) h2
  -- (omegaC * z).im = (-1/2) * z.im + (√3/2) * z.re.
  have hmul_im : (omegaC * z).im = (-1 / 2) * z.im + (Real.sqrt 3 / 2) * z.re := by
    simp [Complex.mul_im, omegaC_re, omegaC_im]
  -- So z.re = c + b/2, wait: (-1/2)*(b√3/2) + (√3/2)*z.re = c√3/2 => z.re = c + b/2!
  -- Wait: toComplex ⟨a, b⟩ has re = a - b/2 and im = b√3/2! So a = c + b!
  refine ⟨⟨c + b, b⟩, ?_⟩
  apply Complex.ext
  · rw [toComplex_re]
    push_cast
    rw [hmul_im, hb] at hc
    nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]
  · rw [toComplex_im, hb]

/-- **Additive character orthogonality on `𝒪 / (n)`**:
`∑_{x ∈ 𝒪/(n)} e(a x / n) = N(n)` if `a = 0`, and `0` otherwise. -/
theorem sum_eMod_eq {n : EisensteinInt} (hn : n ≠ 0) (a : QuotMod n) :
    letI : Fintype (QuotMod n) := @Fintype.ofFinite _ (finite_quotMod hn)
    ∑ x : QuotMod n, eMod n (a * x) = if a = 0 then (normNat n : ℂ) else 0 := by
  letI : Fintype (QuotMod n) := @Fintype.ofFinite _ (finite_quotMod hn)
  by_cases ha : a = 0
  · subst ha
    simp only [zero_mul, eMod_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ↓reduceIte]
    rw [← Nat.card_eq_fintype_card, natCard_quotMod_eq_normNat hn]
  · rw [if_neg ha]
    rcases Ideal.Quotient.mk_surjective a with ⟨x₀, rfl⟩
    have hndvd : ¬ n ∣ x₀ := mt mkMod_eq_zero_iff.mpr ha
    have hex : ∃ y : QuotMod n, eMod n (mkMod n x₀ * y) ≠ 1 := by
      by_contra hall
      push Not at hall
      have h1 : eAdd (toComplex x₀ / toComplex n) = 1 := by
        simpa [eMod_mk hn] using hall (mkMod n 1)
      have h2 : eAdd (omegaC * (toComplex x₀ / toComplex n)) = 1 := by
        have := hall (mkMod n omega)
        rw [← map_mul, eMod_mk hn, map_mul, toComplex_omega] at this
        rwa [show toComplex x₀ * omegaC / toComplex n = omegaC * (toComplex x₀ / toComplex n) by ring] at this
      obtain ⟨k, hk⟩ := mem_range_toComplex_of_eAdd_eq_one h1 h2
      have hn0 : toComplex n ≠ 0 := fun h => hn (toComplex_injective (by simpa using h))
      have hmul : toComplex x₀ = toComplex (n * k) := by
        rw [map_mul, hk, mul_div_cancel₀ _ hn0]
      exact hndvd ⟨k, toComplex_injective hmul⟩
    rcases hex with ⟨y, hy⟩
    set S := ∑ x : QuotMod n, eMod n (mkMod n x₀ * x)
    have hshift : eMod n (mkMod n x₀ * y) * S = S := by
      rw [Finset.mul_sum]
      calc ∑ x : QuotMod n, eMod n (mkMod n x₀ * y) * eMod n (mkMod n x₀ * x)
          = ∑ x : QuotMod n, eMod n (mkMod n x₀ * (y + x)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [mul_add, eMod_add]
        _ = ∑ x : QuotMod n, eMod n (mkMod n x₀ * x) :=
            Fintype.sum_equiv (Equiv.addLeft y) _ _ (fun _ => rfl)
    have hsub : (eMod n (mkMod n x₀ * y) - 1) * S = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hy)

/-! ### Prime-modulus Gauss sums and Jacobi sums -/

/-- `χ_p^j` on `𝒪 / (p)` for `j : ℤ`, using the zero-extension convention (`0` at `0` for `j % 6 ≠ 0`). -/
def chiPowMod (p : EisensteinInt) (j : ℤ) (q : QuotMod p) : ℂ :=
  if hp : IsGoodPrime p then
    Quotient.liftOn' q (fun x =>
      if p ∣ x then 0 else (sexticSym x p) ^ (j % 6).toNat) (fun x y hxy => by
      have hdvd : p ∣ (x - y) := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Quotient.sound' hxy))
      have hiff : p ∣ x ↔ p ∣ y := by
        constructor
        · intro hx; simpa [sub_sub_cancel] using dvd_sub hx hdvd
        · intro hy; simpa [add_sub_cancel] using dvd_add hy hdvd
      by_cases hx : p ∣ x
      · simp [hx, hiff.mp hx]
      · simp [hx, mt hiff.mpr hx, sexticSym_congr hp hdvd])
  else 0

lemma chiPowMod_mk {p : EisensteinInt} (hp : IsGoodPrime p) (j : ℤ) (x : EisensteinInt) :
    chiPowMod p j (mkMod p x) = if p ∣ x then 0 else (sexticSym x p) ^ (j % 6).toNat := by
  simp only [chiPowMod, dif_pos hp]; rfl

lemma chiPowMod_zero {p : EisensteinInt} (hp : IsGoodPrime p) (j : ℤ) :
    chiPowMod p j 0 = 0 := by
  rw [← map_zero (mkMod p), chiPowMod_mk hp]
  simp

lemma chiPowMod_mul {p : EisensteinInt} (hp : IsGoodPrime p) (j : ℤ) (a b : QuotMod p) :
    chiPowMod p j (a * b) = chiPowMod p j a * chiPowMod p j b := by
  rcases Ideal.Quotient.mk_surjective a with ⟨x, rfl⟩
  rcases Ideal.Quotient.mk_surjective b with ⟨y, rfl⟩
  rw [← map_mul, chiPowMod_mk hp, chiPowMod_mk hp, chiPowMod_mk hp]
  by_cases hx : p ∣ x
  · simp [hx, dvd_mul_of_dvd_left hx y]
  · by_cases hy : p ∣ y
    · simp [hy, dvd_mul_of_dvd_right hy x]
    · have hxy : ¬ p ∣ (x * y) := fun h => (hp.2.1.dvd_or_dvd h).elim hx hy
      simp [hx, hy, hxy, sexticSym_mul hp, mul_pow]

lemma chiPowMod_add_exp {p : EisensteinInt} (hp : IsGoodPrime p) (j₁ j₂ : ℤ) (a : QuotMod p) :
    chiPowMod p (j₁ + j₂) a = chiPowMod p j₁ a * chiPowMod p j₂ a := by
  rcases Ideal.Quotient.mk_surjective a with ⟨x, rfl⟩
  rw [chiPowMod_mk hp, chiPowMod_mk hp, chiPowMod_mk hp]
  by_cases hx : p ∣ x
  · simp [hx]
  · simp only [hx, ↓reduceIte, ← pow_add]
    have h6 : (sexticSym x p) ^ 6 = 1 := sexticSym_pow_six hp hx
    have hmod : ((j₁ + j₂) % 6).toNat % 6 = ((j₁ % 6).toNat + (j₂ % 6).toNat) % 6 := by
      omega
    have hpow_mod : ∀ n : ℕ, (sexticSym x p) ^ n = (sexticSym x p) ^ (n % 6) := fun n => by
      conv_lhs => rw [← Nat.div_add_mod n 6]
      rw [pow_add, pow_mul, h6, one_pow, one_mul]
    rw [hpow_mod ((j₁ + j₂) % 6).toNat, hpow_mod ((j₁ % 6).toNat + (j₂ % 6).toNat), hmod]

/-- Unnormalized Gauss sum `g(χ_p^j) = ∑_{x mod p} χ_p^j(x) e(x/p)` for good prime `p`. -/
def gaussSumPrime (j : ℤ) (p : EisensteinInt) : ℂ :=
  if hp : IsGoodPrime p then
    letI : Fintype (QuotMod p) := @Fintype.ofFinite _ (finite_quotMod hp.ne_zero)
    ∑ x : QuotMod p, chiPowMod p j x * eMod p x
  else 0

/-- Normalized Gauss sum `γ_j(p) = N(p)^{-1/2} g(χ_p^j)` for good prime `p`. -/
def gammaPrime (j : ℤ) (p : EisensteinInt) : ℂ :=
  (Real.sqrt (normNat p) : ℂ)⁻¹ * gaussSumPrime j p

/-- Jacobi sum `J(χ_p^{j₁}, χ_p^{j₂}) = ∑_{x mod p} χ_p^{j₁}(x) χ_p^{j₂}(1 - x)`. -/
def jacobiSum (j₁ j₂ : ℤ) (p : EisensteinInt) : ℂ :=
  if hp : IsGoodPrime p then
    letI : Fintype (QuotMod p) := @Fintype.ofFinite _ (finite_quotMod hp.ne_zero)
    ∑ x : QuotMod p, chiPowMod p j₁ x * chiPowMod p j₂ (1 - x)
  else 0

/-- Multiplicative character orthogonality on `𝒪 / (p)` for `6 ∤ j`: `∑_{x mod p} χ_p^j(x) = 0`. -/
lemma sum_chiPowMod_eq_zero {p : EisensteinInt} (hp : IsGoodPrime p) {j : ℤ} (hj : j % 6 ≠ 0) :
    letI : Fintype (QuotMod p) := @Fintype.ofFinite _ (finite_quotMod hp.ne_zero)
    ∑ x : QuotMod p, chiPowMod p j x = 0 := by
  letI : Fintype (QuotMod p) := @Fintype.ofFinite _ (finite_quotMod hp.ne_zero)
  letI : Field (QuotMod p) := fieldQuotModOfPrime hp.2.1
  -- Since (QuotMod p)ˣ is cyclic of order N(p) - 1 divisible by 6, there exists u with χ_p^j(u) ≠ 1.
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (QuotMod p)ˣ)
  have hord : orderOf g = normNat p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
      ← Nat.card_eq_fintype_card, natCard_quotMod_eq_normNat hp.ne_zero]
  rcases Ideal.Quotient.mk_surjective (g : QuotMod p) with ⟨u, hu⟩
  have hu_ndvd : ¬ p ∣ u := by
    intro hdvd
    have h0 : (g : QuotMod p) = 0 := hu ▸ mkMod_eq_zero_iff.mpr hdvd
    exact g.ne_zero h0
  have hchi_ne : chiPowMod p j (g : QuotMod p) ≠ 1 := by
    rw [← hu, chiPowMod_mk hp, if_neg hu_ndvd]
    have hζ_spec := (existsUnique_sextic_root hp hu_ndvd).choose_spec.1
    intro h1
    have hpow_z : toComplex ((existsUnique_sextic_root hp hu_ndvd).choose ^ (j % 6).toNat) =
        toComplex 1 := by
      rw [map_pow, map_one]
      simpa [sexticSym, hp, hu_ndvd] using h1
    have hζk : (existsUnique_sextic_root hp hu_ndvd).choose ^ (j % 6).toNat = 1 :=
      toComplex_injective hpow_z
    have hgk : (g : QuotMod p) ^ ((normNat p - 1) / 6 * (j % 6).toNat) = 1 := by
      rw [pow_mul, ← hu, ← hζ_spec.2, ← map_pow, hζk, map_one]
    have hg_unit : g ^ ((normNat p - 1) / 6 * (j % 6).toNat) = 1 := Units.ext hgk
    have hdvd : orderOf g ∣ (normNat p - 1) / 6 * (j % 6).toNat :=
      orderOf_dvd_of_pow_eq_one hg_unit
    rw [hord] at hdvd
    have h6dvd := six_dvd_normNat_sub_one hp
    rcases h6dvd with ⟨m, hm⟩
    have hm_pos : 0 < m := by
      have h2le : 2 ≤ normNat p := by
        have := normNat_pos hp.ne_zero
        have := hp.normNat_ne_small.1
        omega
      omega
    have hk_pos : 0 < (j % 6).toNat := by omega
    have hk_lt : (j % 6).toNat < 6 := by omega
    rw [hm, Nat.mul_div_right m (by norm_num)] at hdvd
    have hle : 6 * m ≤ m * (j % 6).toNat := Nat.le_of_dvd (Nat.mul_pos hm_pos hk_pos) hdvd
    nlinarith
  set S := ∑ x : QuotMod p, chiPowMod p j x
  have hshift : chiPowMod p j (g : QuotMod p) * S = S := by
    rw [Finset.mul_sum]
    calc ∑ x : QuotMod p, chiPowMod p j (g : QuotMod p) * chiPowMod p j x
        = ∑ x : QuotMod p, chiPowMod p j ((g : QuotMod p) * x) := by
          refine Finset.sum_congr rfl fun x _ => (chiPowMod_mul hp j _ _).symm
      _ = ∑ x : QuotMod p, chiPowMod p j x :=
          Fintype.sum_equiv (Equiv.mulLeft₀ (g : QuotMod p) g.ne_zero) _ _ (fun _ => rfl)
  exact (mul_eq_zero.mp (show (chiPowMod p j (g : QuotMod p) - 1) * S = 0 by
    linear_combination hshift)).resolve_left (sub_ne_zero.mpr hchi_ne)

/-- **Gauss–Jacobi identity** for good prime `p` and `j₁, j₂` with `6 ∤ j₁`, `6 ∤ j₂`, `6 ∤ (j₁ + j₂)`:
`g(j₁) * g(j₂) = J(j₁, j₂) * g(j₁ + j₂)`. -/
theorem gaussSumPrime_mul_gaussSumPrime {p : EisensteinInt} (hp : IsGoodPrime p)
    {j₁ j₂ : ℤ} (h12 : (j₁ + j₂) % 6 ≠ 0) :
    gaussSumPrime j₁ p * gaussSumPrime j₂ p =
      jacobiSum j₁ j₂ p * gaussSumPrime (j₁ + j₂) p := by
  letI : Fintype (QuotMod p) := @Fintype.ofFinite _ (finite_quotMod hp.ne_zero)
  letI : Field (QuotMod p) := fieldQuotModOfPrime hp.2.1
  simp only [gaussSumPrime, jacobiSum, dif_pos hp]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  -- Change variables (x, y) ↦ (x, z - x) where z = x + y.
  have hreidx : ∑ x : QuotMod p, ∑ y : QuotMod p,
      (chiPowMod p j₁ x * eMod p x) * (chiPowMod p j₂ y * eMod p y) =
      ∑ z : QuotMod p, eMod p z * ∑ x : QuotMod p, chiPowMod p j₁ x * chiPowMod p j₂ (z - x) := by
    calc ∑ x : QuotMod p, ∑ y : QuotMod p,
            (chiPowMod p j₁ x * eMod p x) * (chiPowMod p j₂ y * eMod p y)
        = ∑ x : QuotMod p, ∑ z : QuotMod p,
            (chiPowMod p j₁ x * chiPowMod p j₂ (z - x)) * eMod p z := by
          refine Finset.sum_congr rfl fun x _ => ?_
          refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => ?_
          change (chiPowMod p j₁ x * eMod p x) * (chiPowMod p j₂ y * eMod p y) =
            (chiPowMod p j₁ x * chiPowMod p j₂ (x + y - x)) * eMod p (x + y)
          rw [add_sub_cancel_left, eMod_add]
          ring
      _ = ∑ z : QuotMod p, ∑ x : QuotMod p,
            (chiPowMod p j₁ x * chiPowMod p j₂ (z - x)) * eMod p z := Finset.sum_comm
      _ = ∑ z : QuotMod p, eMod p z *
            ∑ x : QuotMod p, chiPowMod p j₁ x * chiPowMod p j₂ (z - x) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
  rw [hreidx]
  -- For z = 0: inner sum is χ_p^{j₂}(-1) * ∑_x χ_p^{j₁+j₂}(x) = 0.
  -- For z ≠ 0: substitute x = z * t to get χ_p^{j₁+j₂}(z) * J(j₁, j₂).
  have hterm : ∀ z : QuotMod p,
      eMod p z * (∑ x : QuotMod p, chiPowMod p j₁ x * chiPowMod p j₂ (z - x)) =
      (∑ t : QuotMod p, chiPowMod p j₁ t * chiPowMod p j₂ (1 - t)) *
        (chiPowMod p (j₁ + j₂) z * eMod p z) := by
    intro z
    by_cases hz : z = 0
    · subst hz
      rw [chiPowMod_zero hp, zero_mul, mul_zero]
      have h0 : ∑ x : QuotMod p, chiPowMod p j₁ x * chiPowMod p j₂ (0 - x) = 0 := by
        calc ∑ x : QuotMod p, chiPowMod p j₁ x * chiPowMod p j₂ (0 - x)
            = chiPowMod p j₂ (-1) * ∑ x : QuotMod p, chiPowMod p (j₁ + j₂) x := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [zero_sub, show -x = (-1 : QuotMod p) * x by ring, chiPowMod_mul hp,
                chiPowMod_add_exp hp]
              ring
          _ = 0 := by rw [sum_chiPowMod_eq_zero hp h12, mul_zero]
      rw [h0, mul_zero]
    · have hsub : ∑ x : QuotMod p, chiPowMod p j₁ x * chiPowMod p j₂ (z - x) =
          chiPowMod p (j₁ + j₂) z *
            ∑ t : QuotMod p, chiPowMod p j₁ t * chiPowMod p j₂ (1 - t) := by
        rw [Finset.mul_sum]
        refine (Fintype.sum_equiv (Equiv.mulLeft₀ z hz) _ _ fun t => ?_).symm
        simp only [Equiv.mulLeft₀_apply]
        have hzt : z - z * t = z * (1 - t) := by ring
        rw [hzt, chiPowMod_mul hp, chiPowMod_mul hp, chiPowMod_add_exp hp]
        ring
      rw [hsub]; ring
  rw [Finset.sum_congr rfl (fun z _ => hterm z), ← Finset.mul_sum]

/-- Inverse Gauss sum identity: `g(j) * g(-j) = N(p) * χ_p^j(-1)` for `6 ∤ j`. -/
theorem gaussSumPrime_mul_neg {p : EisensteinInt} (hp : IsGoodPrime p) {j : ℤ} (hj : j % 6 ≠ 0) :
    gaussSumPrime j p * gaussSumPrime (-j) p = (normNat p : ℂ) * chiPowMod p j (-1) := by
  letI : Fintype (QuotMod p) := @Fintype.ofFinite _ (finite_quotMod hp.ne_zero)
  letI : Field (QuotMod p) := fieldQuotModOfPrime hp.2.1
  simp only [gaussSumPrime, dif_pos hp]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  -- Group by y = -t * x for x ≠ 0 (since chiPowMod p j 0 = 0).
  have h1 : ∑ x : QuotMod p, ∑ y : QuotMod p,
      (chiPowMod p j x * eMod p x) * (chiPowMod p (-j) y * eMod p y) =
      ∑ x : QuotMod p, if x = 0 then 0 else
        ∑ t : QuotMod p, (chiPowMod p j x * chiPowMod p (-j) (x * t)) * eMod p (x * (1 + t)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x = 0
    · subst hx; simp [chiPowMod_zero hp]
    · rw [if_neg hx]
      refine (Fintype.sum_equiv (Equiv.mulLeft₀ x hx) _ _ fun t => ?_).symm
      simp only [Equiv.mulLeft₀_apply]
      rw [mul_add, mul_one, eMod_add]
      ring
  rw [h1]
  have h2 : ∀ x : QuotMod p, (if x = 0 then (0 : ℂ) else
      ∑ t : QuotMod p, (chiPowMod p j x * chiPowMod p (-j) (x * t)) * eMod p (x * (1 + t))) =
      if x = 0 then 0 else ∑ t : QuotMod p, chiPowMod p (-j) t * eMod p (x * (1 + t)) := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [chiPowMod_mul hp]
      have hprod : chiPowMod p j x * chiPowMod p (-j) x = 1 := by
        rw [← chiPowMod_add_exp hp, add_neg_cancel]
        rcases Ideal.Quotient.mk_surjective x with ⟨u, rfl⟩
        have hu : ¬ p ∣ u := mt mkMod_eq_zero_iff.mpr hx
        simp [chiPowMod_mk hp, hu]
      calc (chiPowMod p j x * (chiPowMod p (-j) x * chiPowMod p (-j) t)) * eMod p (x * (1 + t))
          = ((chiPowMod p j x * chiPowMod p (-j) x) * chiPowMod p (-j) t) * eMod p (x * (1 + t)) := by ring
        _ = chiPowMod p (-j) t * eMod p (x * (1 + t)) := by rw [hprod, one_mul]
  rw [Finset.sum_congr rfl (fun x _ => h2 x)]
  -- Extend x = 0 back into the sum (the x = 0 term is ∑_t χ_p^{-j}(t) = 0!).
  have hnegj : (-j) % 6 ≠ 0 := by omega
  have hx0 : ∑ t : QuotMod p, chiPowMod p (-j) t * eMod p (0 * (1 + t)) = 0 := by
    simp [eMod_zero, sum_chiPowMod_eq_zero hp hnegj]
  have h3 : (∑ x : QuotMod p, if x = 0 then (0 : ℂ) else
      ∑ t : QuotMod p, chiPowMod p (-j) t * eMod p (x * (1 + t))) =
      ∑ x : QuotMod p, ∑ t : QuotMod p, chiPowMod p (-j) t * eMod p (x * (1 + t)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x = 0
    · subst hx; rw [if_pos rfl, ← hx0]
    · simp [hx]
  rw [h3, Finset.sum_comm]
  have h4 : ∀ t : QuotMod p,
      ∑ x : QuotMod p, chiPowMod p (-j) t * eMod p (x * (1 + t)) =
      if t = -1 then (normNat p : ℂ) * chiPowMod p (-j) (-1) else 0 := by
    intro t
    rw [← Finset.mul_sum]
    have hsum : ∑ x : QuotMod p, eMod p (x * (1 + t)) =
        if 1 + t = 0 then (normNat p : ℂ) else 0 := by
      have := sum_eMod_eq hp.ne_zero (1 + t)
      convert this using 1
      refine Finset.sum_congr rfl fun x _ => by rw [mul_comm]
    rw [hsum]
    have hiff : (1 + t = 0) ↔ t = -1 := by
      constructor
      · intro h; linear_combination h
      · rintro rfl; ring
    by_cases ht : t = -1
    · rw [if_pos (hiff.mpr ht), if_pos ht, ht, mul_comm]
    · rw [if_neg (mt hiff.mp ht), if_neg ht, mul_zero]
  rw [Finset.sum_congr rfl (fun t _ => h4 t), Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  -- Show chiPowMod p (-j) (-1) = chiPowMod p j (-1) (since (-1)^2 = 1!).
  congr 1
  have hsq : chiPowMod p j (-1) * chiPowMod p j (-1) = 1 := by
    rw [← chiPowMod_mul hp, show (-1 : QuotMod p) * (-1) = 1 by ring, ← map_one (mkMod p)]
    have h1' : ¬ p ∣ 1 := fun h => hp.2.1.not_unit (isUnit_of_dvd_one h)
    rw [chiPowMod_mk hp, if_neg h1', sexticSym_one hp, one_pow]
  have hinv : chiPowMod p j (-1) * chiPowMod p (-j) (-1) = 1 := by
    rw [← chiPowMod_add_exp hp, add_neg_cancel, ← map_one (mkMod p), ← map_neg]
    have h1' : ¬ p ∣ (-1 : EisensteinInt) := fun h =>
      hp.2.1.not_unit (isUnit_of_dvd_unit h isUnit_one.neg)
    rw [chiPowMod_mk hp, if_neg h1']
    simp
  have hne : chiPowMod p j (-1) ≠ 0 := by
    intro h; rw [h, zero_mul] at hsq; exact zero_ne_one hsq
  exact mul_left_cancel₀ hne (hinv.trans hsq.symm)

/-- Normalized inverse Gauss sum identity: `γ_j(p) * γ_{-j}(p) = χ_p^j(-1)` for `6 ∤ j`. -/
theorem gammaPrime_mul_neg {p : EisensteinInt} (hp : IsGoodPrime p) {j : ℤ} (hj : j % 6 ≠ 0) :
    gammaPrime j p * gammaPrime (-j) p = chiPowMod p j (-1) := by
  unfold gammaPrime
  have hN : (normNat p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (normNat_pos hp.ne_zero).ne'
  have hsq : (Real.sqrt (normNat p) : ℂ) * (Real.sqrt (normNat p) : ℂ) = (normNat p : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  calc (Real.sqrt (normNat p) : ℂ)⁻¹ * gaussSumPrime j p *
        ((Real.sqrt (normNat p) : ℂ)⁻¹ * gaussSumPrime (-j) p)
      = ((Real.sqrt (normNat p) : ℂ) * (Real.sqrt (normNat p) : ℂ))⁻¹ *
        (gaussSumPrime j p * gaussSumPrime (-j) p) := by rw [mul_inv]; ring
    _ = (normNat p : ℂ)⁻¹ * ((normNat p : ℂ) * chiPowMod p j (-1)) := by
        rw [hsq, gaussSumPrime_mul_neg hp hj]
    _ = chiPowMod p j (-1) := by field_simp [hN]

/-- A good prime `p` does not divide `2`. -/
lemma IsGoodPrime.not_dvd_two {p : EisensteinInt} (hp : IsGoodPrime p) :
    ¬ p ∣ (2 : EisensteinInt) := by
  rintro ⟨k, hk⟩
  have hmul : normNat p * normNat k = 4 := by
    have h := congrArg normNat hk
    rw [normNat_mul] at h
    have h2N : normNat (2 : EisensteinInt) = 4 := by decide
    omega
  have hne := hp.normNat_ne_small
  have h2le : 2 ≤ normNat p := by have := normNat_pos hp.ne_zero; omega
  have hkpos : 1 ≤ normNat k := by
    have hk0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact (by decide : (2 : EisensteinInt) ≠ 0) hk
    exact normNat_pos hk0
  have hk2 : normNat k ≤ 2 := by nlinarith
  have hp2 : normNat p = 2 := by interval_cases normNat k <;> omega
  have hZ : normZ p = 2 := by rw [← normNat_coe_int, hp2]; rfl
  have h4a := four_mul_normZ' p
  have h4b := four_mul_normZ p
  have ha : -1 ≤ p.a ∧ p.a ≤ 1 := by constructor <;> nlinarith [sq_nonneg (2 * p.b - p.a)]
  have hb : -1 ≤ p.b ∧ p.b ≤ 1 := by constructor <;> nlinarith [sq_nonneg (2 * p.a - p.b)]
  have ha' : p.a = -1 ∨ p.a = 0 ∨ p.a = 1 := by omega
  have hb' : p.b = -1 ∨ p.b = 0 ∨ p.b = 1 := by omega
  rcases ha' with ha' | ha' | ha' <;> rcases hb' with hb' | hb' | hb' <;>
    (unfold normZ at hZ; rw [ha', hb'] at hZ; norm_num at hZ)

/-- `χ_p(4) * J(χ_p, χ_p) = J(χ_p, χ_p^3)` (Appendix A.1, line 2707). -/
theorem chi_four_mul_jacobi {p : EisensteinInt} (hp : IsGoodPrime p) :
    chi p 4 * jacobiSum 1 1 p = jacobiSum 1 3 p := by
  letI : Fintype (QuotMod p) := @Fintype.ofFinite _ (finite_quotMod hp.ne_zero)
  letI : Field (QuotMod p) := fieldQuotModOfPrime hp.2.1
  have h2ne : (mkMod p 2 : QuotMod p) ≠ 0 := mt mkMod_eq_zero_iff.mp hp.not_dvd_two
  have h2_eq : mkMod p 2 = (2 : QuotMod p) := map_ofNat (mkMod p) 2
  have h4_eq : mkMod p 4 = (4 : QuotMod p) := map_ofNat (mkMod p) 4
  have hchi4 : chi p 4 = chiPowMod p 1 (mkMod p 4) := by
    rw [chi_prime hp, chiPowMod_mk hp]
    have h4ndvd : ¬ p ∣ (4 : EisensteinInt) := by
      intro h4
      have h4eq : (4 : EisensteinInt) = 2 * 2 := by ring
      rw [h4eq] at h4
      exact (hp.2.1.dvd_or_dvd h4).elim hp.not_dvd_two hp.not_dvd_two
    simp [h4ndvd]
  simp only [jacobiSum, dif_pos hp]
  rw [hchi4, Finset.mul_sum]
  have hlhs : ∑ x : QuotMod p, chiPowMod p 1 (mkMod p 4) *
      (chiPowMod p 1 x * chiPowMod p 1 (1 - x)) =
      ∑ y : QuotMod p, chiPowMod p 1 y *
        ((Finset.univ.filter (fun x : QuotMod p => (mkMod p 4) * x * (1 - x) = y)).card : ℂ) := by
    calc ∑ x : QuotMod p, chiPowMod p 1 (mkMod p 4) * (chiPowMod p 1 x * chiPowMod p 1 (1 - x))
        = ∑ x : QuotMod p, chiPowMod p 1 ((mkMod p 4) * x * (1 - x)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [chiPowMod_mul hp, chiPowMod_mul hp]; ring
      _ = ∑ y : QuotMod p, ∑ x ∈ Finset.univ.filter (fun x : QuotMod p =>
            (mkMod p 4) * x * (1 - x) = y), chiPowMod p 1 ((mkMod p 4) * x * (1 - x)) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : QuotMod p => (mkMod p 4) * x * (1 - x))
            (t := Finset.univ) (fun _ _ => mem_univ _)]
      _ = ∑ y : QuotMod p, chiPowMod p 1 y *
            ((Finset.univ.filter (fun x : QuotMod p => (mkMod p 4) * x * (1 - x) = y)).card : ℂ) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2])]
          simp [mul_comm]
  rw [hlhs]
  have hcount : ∀ y : QuotMod p,
      ((Finset.univ.filter (fun x : QuotMod p => (mkMod p 4) * x * (1 - x) = y)).card : ℂ) =
      1 + chiPowMod p 3 (1 - y) := by
    intro y
    have h2ne' : (2 : QuotMod p) ≠ 0 := h2_eq ▸ h2ne
    let e : QuotMod p ≃ QuotMod p :=
      { toFun := fun x => 2 * x - 1
        invFun := fun u => (2 : QuotMod p)⁻¹ * (u + 1)
        left_inv := fun x => by field_simp [h2ne']; ring
        right_inv := fun u => by field_simp [h2ne']; ring }
    have hcard_eq : (Finset.univ.filter (fun x : QuotMod p => (mkMod p 4) * x * (1 - x) = y)).card =
        (Finset.univ.filter (fun u : QuotMod p => u ^ 2 = 1 - y)).card := by
      refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
      · intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        change (2 * x - 1) ^ 2 = 1 - y
        rw [h4_eq] at hx
        rw [← hx]; ring
      · intro x₁ _ x₂ _ h; exact e.injective h
      · intro u hu
        simp only [mem_filter, mem_univ, true_and] at hu ⊢
        refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
        have heq : (2 * e.symm u - 1) ^ 2 = 1 - y := by
          have : 2 * e.symm u - 1 = u := e.apply_symm_apply u
          rw [this]; exact hu
        rw [h4_eq]
        linear_combination -heq
    rw [hcard_eq]
    set w : QuotMod p := 1 - y
    by_cases hw : w = 0
    · rw [hw]
      have hset : Finset.univ.filter (fun u : QuotMod p => u ^ 2 = 0) = {0} := by
        ext u; simp
      rw [hset, card_singleton, chiPowMod_zero hp]; simp
    · rcases Ideal.Quotient.mk_surjective w with ⟨v, hv_eq⟩
      rw [← hv_eq] at hw ⊢
      have hv : ¬ p ∣ v := mt mkMod_eq_zero_iff.mpr hw
      -- chiPowMod p 3 (mkMod p v) is ±1, and equals 1 iff v is a square mod p.
      have hchi3_sq : (chiPowMod p 3 (mkMod p v)) ^ 2 = 1 := by
        rw [chiPowMod_mk hp, if_neg hv]
        have h6 : (sexticSym v p) ^ 6 = 1 := sexticSym_pow_six hp hv
        change ((sexticSym v p) ^ 3) ^ 2 = 1
        rw [← pow_mul]; exact h6
      have hpm : chiPowMod p 3 (mkMod p v) = 1 ∨ chiPowMod p 3 (mkMod p v) = -1 :=
        sq_eq_one_iff.mp hchi3_sq
      -- Check if ∃ u, u^2 = mkMod p v.
      by_cases hsq : ∃ u : QuotMod p, u ^ 2 = mkMod p v
      · rcases hsq with ⟨u₀, hu₀⟩
        have hu₀_ne : u₀ ≠ 0 := by rintro rfl; simp at hu₀; exact hw hu₀.symm
        have hneg_ne : u₀ ≠ -u₀ := by
          intro h
          have : mkMod p 2 * u₀ = 0 := by
            have h2' : mkMod p 2 = (1 : QuotMod p) + 1 := by
              rw [← map_one (mkMod p), ← map_add]; congr 1
            rw [h2']; linear_combination h
          exact (mul_eq_zero.mp this).elim h2ne hu₀_ne
        have hset : Finset.univ.filter (fun u : QuotMod p => u ^ 2 = mkMod p v) = {u₀, -u₀} := by
          ext u
          simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          rw [← hu₀, sq_eq_sq_iff_eq_or_eq_neg]
        rw [hset, Finset.card_pair hneg_ne]
        -- Since u₀^2 = mkMod p v, chiPowMod p 3 (mkMod p v) = (chiPowMod p 3 u₀)^2 = 1.
        have hval1 : chiPowMod p 3 (mkMod p v) = 1 := by
          rw [← hu₀, sq, chiPowMod_mul hp]
          rcases Ideal.Quotient.mk_surjective u₀ with ⟨u₁, rfl⟩
          have hu₁ : ¬ p ∣ u₁ := mt mkMod_eq_zero_iff.mpr hu₀_ne
          rw [chiPowMod_mk hp, if_neg hu₁]
          have h6 : (sexticSym u₁ p) ^ 6 = 1 := sexticSym_pow_six hp hu₁
          change (sexticSym u₁ p) ^ 3 * (sexticSym u₁ p) ^ 3 = 1
          rw [← pow_add]; exact h6
        rw [hval1]; norm_num
      · -- No square root -> filter is empty, and chiPowMod p 3 (mkMod p v) = -1.
        have hset : Finset.univ.filter (fun u : QuotMod p => u ^ 2 = mkMod p v) = ∅ := by
          ext u; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          intro hu; exact hsq ⟨u, hu⟩
        rw [hset, card_empty]
        -- Show chiPowMod p 3 (mkMod p v) ≠ 1 using cyclic generator of (QuotMod p)ˣ.
        have hne1 : chiPowMod p 3 (mkMod p v) ≠ 1 := by
          intro h1
          obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (QuotMod p)ˣ)
          have hord : orderOf g = normNat p - 1 := by
            rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
              ← Nat.card_eq_fintype_card, natCard_quotMod_eq_normNat hp.ne_zero]
          let gv : (QuotMod p)ˣ := Units.mk0 (mkMod p v) hw
          obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg gv)
          -- If k is even, mkMod p v is a square, contradicting hsq!
          by_cases heven : Even k
          · rcases heven with ⟨m, rfl⟩
            apply hsq
            refine ⟨((g ^ m : (QuotMod p)ˣ) : QuotMod p), ?_⟩
            rw [sq, ← Units.val_mul, ← zpow_add, hk]; rfl
          · -- k is odd, so (mkMod p v)^((q-1)/2) = g^(k*(q-1)/2) = -1 ≠ 1!
            have hchi_eq : mkMod p ((existsUnique_sextic_root hp hv).choose ^ 3) = 1 := by
              rw [chiPowMod_mk hp, if_neg hv] at h1
              have htoC : toComplex ((existsUnique_sextic_root hp hv).choose ^ 3) = toComplex 1 := by
                simpa [sexticSym, hp, hv] using h1
              rw [toComplex_injective htoC, map_one]
            have hhalf : (mkMod p v) ^ ((normNat p - 1) / 2) = 1 := by
              have h6 := six_dvd_normNat_sub_one hp
              have hdiv : (normNat p - 1) / 2 = (normNat p - 1) / 6 * 3 := by omega
              rw [hdiv, pow_mul, ← (existsUnique_sextic_root hp hv).choose_spec.1.2, ← map_pow]
              exact hchi_eq
            have hgv : gv ^ ((normNat p - 1) / 2) = 1 := Units.ext hhalf
            rw [← hk, ← zpow_natCast, ← zpow_mul] at hgv
            have hdvd : (orderOf g : ℤ) ∣ k * ((normNat p - 1) / 2 : ℕ) :=
              orderOf_dvd_iff_zpow_eq_one.mpr hgv
            rw [hord] at hdvd
            rcases six_dvd_normNat_sub_one hp with ⟨m, hm⟩
            have hm_pos : 0 < m := by
              have := normNat_pos hp.ne_zero
              have := hp.normNat_ne_small.1
              omega
            rw [hm, show 6 * m / 2 = 3 * m by omega] at hdvd
            rcases hdvd with ⟨t, ht⟩
            push_cast at ht
            have hm' : (0 : ℤ) < m := Int.natCast_pos.mpr hm_pos
            have h2t : k = 2 * t := by nlinarith
            exact heven ⟨t, by linarith⟩
        rcases hpm with h1 | hm1
        · exact (hne1 h1).elim
        · rw [hm1]; norm_num
  rw [Finset.sum_congr rfl (fun y _ => by rw [hcount y])]
  simp_rw [mul_add, mul_one]
  rw [Finset.sum_add_distrib, sum_chiPowMod_eq_zero hp (by norm_num), zero_add]

end EisensteinInt
end QuasiRiemannHypothesis
