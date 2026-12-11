import QuasiRiemannHypothesis.ReciprocityLaws

/-!
# Composite Normalized Gauss Sums and Arithmetic Identities

This module defines the normalized Gauss sums `γ_j(n)` for arbitrary squarefree primary
moduli `n` coprime to `2`, proves their Chinese Remainder Theorem multiplicativity, and
derives the composite arithmetic identities of `paper2.tex` (Lemma 3.1 / Appendix A.1):

* `gamma_mul_of_coprime`: `γ_j(a b) = γ_j(a) γ_j(b) χ_a(b)^j χ_b(a)^j`.
* `gamma_two_cube`: `γ_2(n)³ = μ(n) α(n)` (\eqref{eq:gj}).
* `gamma_one_mul_two`: `γ_1(n) γ_2(n) = μ(n) α(n) G_arith(n)` (\eqref{eq:gj}),
  where `G_arith(n) = conj(χ_n(4)) γ_3(n)` (\eqref{eq:g}).
* `gamma_one_mul_neg_one`: `γ_1(n) γ_{-1}(n) = χ_n(-1)` (\eqref{eq:g}).
* `convert1`, `convert2`: identities \eqref{eq:convert1} and \eqref{eq:convert2}.
* `a_xi_mul_of_coprime`: `a_ξ(a b) = a_ξ(a) a_ξ(b) χ_b(a)⁴` (\eqref{eq:crt-a}).
-/

noncomputable section

open Complex Real Finset
open scoped Classical

namespace QuasiRiemannHypothesis
namespace EisensteinInt

/-! ### 1. General character powers on `QuotMod n` and composite Gauss sums -/

/-- `chi n u` depends only on `u mod n` when `IsPrimary n` and `¬ 2 ∣ n`. -/
lemma chi_congr {n u v : EisensteinInt} (hn : IsPrimary n) (h2 : ¬ (2 : EisensteinInt) ∣ n)
    (h : n ∣ (u - v)) : chi n u = chi n v := by
  unfold chi
  refine Finset.prod_congr rfl fun p hp => ?_
  obtain ⟨hp_prim, hp_prime, hp_dvd⟩ := (mem_primaryPrimesOf_iff hn).mp hp
  have hp_good : IsGoodPrime p := ⟨hp_prim, hp_prime, fun h2p => h2 (h2p.trans hp_dvd)⟩
  rw [sexticSym_congr hp_good (hp_dvd.trans h)]

/-- `‖chi n u‖ = 1` when `IsPrimary n`, `¬ 2 ∣ n`, and `IsCoprime n u`. -/
lemma norm_chi_of_isCoprime {n u : EisensteinInt} (hn : IsPrimary n)
    (h2 : ¬ (2 : EisensteinInt) ∣ n) (hcop : IsCoprime n u) : ‖chi n u‖ = 1 := by
  unfold chi
  rw [norm_prod]
  refine Finset.prod_eq_one fun p hp => ?_
  obtain ⟨hp_prim, hp_prime, hp_dvd⟩ := (mem_primaryPrimesOf_iff hn).mp hp
  have hp_good : IsGoodPrime p := ⟨hp_prim, hp_prime, fun h2p => h2 (h2p.trans hp_dvd)⟩
  have hndvd : ¬ p ∣ u := fun hpu =>
    hp_prime.not_unit (hcop.isUnit_of_dvd' hp_dvd hpu)
  rw [norm_pow, norm_sexticSym_of_not_dvd hp_good hndvd, one_pow]

/-- `(chi n u) ^ 6 = 1` when `IsPrimary n`, `¬ 2 ∣ n`, and `IsCoprime n u`. -/
lemma chi_pow_six {n u : EisensteinInt} (hn : IsPrimary n)
    (h2 : ¬ (2 : EisensteinInt) ∣ n) (hcop : IsCoprime n u) : (chi n u) ^ 6 = 1 := by
  unfold chi
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun p hp => ?_
  obtain ⟨hp_prim, hp_prime, hp_dvd⟩ := (mem_primaryPrimesOf_iff hn).mp hp
  have hp_good : IsGoodPrime p := ⟨hp_prim, hp_prime, fun h2p => h2 (h2p.trans hp_dvd)⟩
  have hndvd : ¬ p ∣ u := fun hpu =>
    hp_prime.not_unit (hcop.isUnit_of_dvd' hp_dvd hpu)
  rw [← pow_mul, mul_comm, pow_mul, sexticSym_pow_six hp_good hndvd, one_pow]

/-- `chi n u = 0` when `IsPrimary n`, `¬ 2 ∣ n`, and `¬ IsCoprime n u`. -/
lemma chi_eq_zero_of_not_isCoprime {n u : EisensteinInt} (hn : IsPrimary n)
    (h2 : ¬ (2 : EisensteinInt) ∣ n) (hncop : ¬ IsCoprime n u) : chi n u = 0 := by
  -- Since n and u are not coprime in the Euclidean domain EisensteinInt, gcd n u is not a unit.
  have hgcd_nu : ¬ IsUnit (EuclideanDomain.gcd n u) := by
    intro hu
    apply hncop
    have h1 := EuclideanDomain.gcd_eq_gcd_ab n u
    rcases isUnit_iff_exists_inv.mp hu with ⟨c, hc⟩
    refine ⟨EuclideanDomain.gcdA n u * c, EuclideanDomain.gcdB n u * c, ?_⟩
    calc EuclideanDomain.gcdA n u * c * n + EuclideanDomain.gcdB n u * c * u
        = (n * EuclideanDomain.gcdA n u + u * EuclideanDomain.gcdB n u) * c := by ring
      _ = EuclideanDomain.gcd n u * c := by rw [← h1]
      _ = 1 := hc
  have hgcd_ne0 : EuclideanDomain.gcd n u ≠ 0 := fun h0 =>
    hn.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left n u))
  obtain ⟨p₀, hp₀_irred, hp₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hgcd_nu hgcd_ne0
  have hp₀_prime : Prime p₀ := irreducible_iff_prime.mp hp₀_irred
  have hp₀_dvd_n : p₀ ∣ n := hp₀_dvd.trans (EuclideanDomain.gcd_dvd_left n u)
  have hp₀_dvd_u : p₀ ∣ u := hp₀_dvd.trans (EuclideanDomain.gcd_dvd_right n u)
  have hp₀_nlam : ¬ lam ∣ p₀ := fun h => hn.not_lam_dvd (h.trans hp₀_dvd_n)
  let p := primaryGen p₀
  have hp_prim : IsPrimary p := isPrimary_primaryGen hp₀_nlam
  have hp_assoc : Associated p p₀ := associated_primaryGen hp₀_nlam
  have hp_prime : Prime p := hp_assoc.prime_iff.mpr hp₀_prime
  have hp_dvd_n : p ∣ n := hp_assoc.dvd_iff_dvd_left.mpr hp₀_dvd_n
  have hp_dvd_u : p ∣ u := hp_assoc.dvd_iff_dvd_left.mpr hp₀_dvd_u
  have hp_mem : p ∈ primaryPrimesOf n := (mem_primaryPrimesOf_iff hn).mpr ⟨hp_prim, hp_prime, hp_dvd_n⟩
  have hp_exp_pos : 0 < primeExp p n := by
    unfold primeExp
    rw [Multiset.count_pos]
    have hle := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      hp_prime.ne_zero hn.ne_zero).mp hp_dvd_n
    rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hp_prime.irreducible] at hle
    exact Multiset.singleton_le.mp hle
  have hp_good : IsGoodPrime p := ⟨hp_prim, hp_prime, fun h => h2 (h.trans hp_dvd_n)⟩
  have hzero : sexticSym u p = 0 := by simp [sexticSym, dif_pos hp_good, hp_dvd_u]
  unfold chi
  exact Finset.prod_eq_zero hp_mem (by rw [hzero, zero_pow hp_exp_pos.ne'])

/-- The `j`-th power of `χ_n` as a function on `QuotMod n`, extended by `0` on non-units. -/
def chiPowModGen (n : EisensteinInt) (j : ℤ) (x : QuotMod n) : ℂ :=
  if hn : IsPrimary n ∧ ¬ (2 : EisensteinInt) ∣ n then
    Quotient.liftOn' x (fun u =>
      if IsCoprime n u then (chi n u) ^ (j % 6).toNat else 0) (fun u v huv => by
      have hdvd : n ∣ (u - v) :=
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Quotient.sound' huv))
      have hcop_iff : IsCoprime n u ↔ IsCoprime n v := by
        constructor
        · rintro ⟨r, s, hrs⟩
          rcases hdvd with ⟨k, hk⟩
          refine ⟨r + s * k, s, ?_⟩
          have hv : u = v + n * k := by linear_combination hk
          rw [hv] at hrs; linear_combination hrs
        · rintro ⟨r, s, hrs⟩
          rcases hdvd with ⟨k, hk⟩
          refine ⟨r - s * k, s, ?_⟩
          have hu : v = u - n * k := by linear_combination -hk
          rw [hu] at hrs; linear_combination hrs
      by_cases hcu : IsCoprime n u
      · rw [if_pos hcu, if_pos (hcop_iff.mp hcu), chi_congr hn.1 hn.2 hdvd]
      · rw [if_neg hcu, if_neg (mt hcop_iff.mpr hcu)])
  else 0

lemma chiPowModGen_mk {n : EisensteinInt} (hn : IsPrimary n) (h2 : ¬ (2 : EisensteinInt) ∣ n)
    (j : ℤ) (u : EisensteinInt) :
    chiPowModGen n j (mkMod n u) =
      if IsCoprime n u then (chi n u) ^ (j % 6).toNat else 0 := by
  simp only [chiPowModGen, dif_pos (⟨hn, h2⟩ : IsPrimary n ∧ ¬ (2 : EisensteinInt) ∣ n)]; rfl

lemma chiPowModGen_prime {p : EisensteinInt} (hp : IsGoodPrime p) (j : ℤ) (x : QuotMod p) :
    chiPowModGen p j x = chiPowMod p j x := by
  rcases Ideal.Quotient.mk_surjective x with ⟨u, rfl⟩
  rw [chiPowModGen_mk hp.1 hp.2.2, chiPowMod_mk hp, chi_prime hp]
  have hiff : IsCoprime p u ↔ ¬ p ∣ u :=
    (irreducible_iff_prime.mpr hp.2.1).coprime_iff_not_dvd
  by_cases hu : p ∣ u
  · rw [if_pos hu, if_neg (mt hiff.mp (not_not.mpr hu))]
  · rw [if_neg hu, if_pos (hiff.mpr hu)]

/-- General Gauss sum `g(χ_n^j) = ∑_{x mod n} χ_n(x)^j e(x/n)`. -/
def gaussSum (j : ℤ) (n : EisensteinInt) : ℂ :=
  if hn : IsPrimary n ∧ ¬ (2 : EisensteinInt) ∣ n then
    letI : Fintype (QuotMod n) := @Fintype.ofFinite _ (finite_quotMod hn.1.ne_zero)
    ∑ x : QuotMod n, chiPowModGen n j x * eMod n x
  else 0

/-- General normalized Gauss sum `γ_j(n) = g(χ_n^j) / √N(n)`. -/
def gamma (j : ℤ) (n : EisensteinInt) : ℂ :=
  (Real.sqrt (normNat n) : ℂ)⁻¹ * gaussSum j n

/-- Arithmetic factor `G_arith(n) = conj(χ_n(4)) γ_3(n)` (`paper2.tex` \eqref{eq:g}). -/
def G_arith (n : EisensteinInt) : ℂ :=
  starRingEnd ℂ (chi n 4) * gamma 3 n

/-- Twisted cubic Gauss-sum coefficient `a_ξ(n) = conj(α(n)) γ_2(n) ξ(n)`. -/
def a_xi {m : EisensteinInt} (ξ : RayClassChar m) (n : EisensteinInt) : ℂ :=
  starRingEnd ℂ (alpha n) * gamma 2 n * ξ.eval n

lemma gaussSum_one (j : ℤ) : gaussSum j 1 = 1 := by
  have h1 : IsPrimary (1 : EisensteinInt) ∧ ¬ (2 : EisensteinInt) ∣ (1 : EisensteinInt) :=
    ⟨isPrimary_one, fun h => by
      have := normNat_dvd_of_dvd h; rw [show normNat 2 = 4 by decide, normNat_one] at this; omega⟩
  letI : Fintype (QuotMod (1 : EisensteinInt)) := @Fintype.ofFinite _ (finite_quotMod one_ne_zero)
  simp only [gaussSum, dif_pos h1]
  have hsub : Subsingleton (QuotMod (1 : EisensteinInt)) := by
    refine ⟨fun x y => ?_⟩
    rcases Ideal.Quotient.mk_surjective x with ⟨u, rfl⟩
    rcases Ideal.Quotient.mk_surjective y with ⟨v, rfl⟩
    exact mkMod_eq_iff.mpr (one_dvd _)
  have huniv : (Finset.univ : Finset (QuotMod (1 : EisensteinInt))) = {0} := by
    ext x; simp [Subsingleton.elim x 0]
  rw [huniv, Finset.sum_singleton, ← map_zero (mkMod 1), chiPowModGen_mk h1.1 h1.2,
    if_pos isCoprime_one_left, chi_one, one_pow, one_mul, map_zero, eMod_zero]

lemma gamma_one (j : ℤ) : gamma j 1 = 1 := by
  simp [gamma, gaussSum_one]

lemma gaussSum_prime {p : EisensteinInt} (hp : IsGoodPrime p) (j : ℤ) :
    gaussSum j p = gaussSumPrime j p := by
  letI : Fintype (QuotMod p) := @Fintype.ofFinite _ (finite_quotMod hp.ne_zero)
  simp only [gaussSum, gaussSumPrime, dif_pos (⟨hp.1, hp.2.2⟩ : IsPrimary p ∧ ¬ (2 : EisensteinInt) ∣ p),
    dif_pos hp]
  refine Finset.sum_congr rfl fun x _ => by rw [chiPowModGen_prime hp]

lemma gamma_prime {p : EisensteinInt} (hp : IsGoodPrime p) (j : ℤ) :
    gamma j p = gammaPrime j p := by
  simp only [gamma, gammaPrime, gaussSum_prime hp]

lemma alpha_mul_conj_alpha {n : EisensteinInt} (hn : n ≠ 0) :
    starRingEnd ℂ (alpha n) * alpha n = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_alpha hn]
  norm_num

/-! ### 2. CRT bijection and multiplicativity of `gaussSum` and `gamma` -/

/-- The CRT bijection `QuotMod a × QuotMod b ≃ QuotMod (a * b)` given by
`(x, y) ↦ b * x + a * y (mod a * b)` for coprime `a, b`. -/
def crtEquiv {a b : EisensteinInt} (hcop : IsCoprime a b) :
    QuotMod a × QuotMod b ≃ QuotMod (a * b) := by
  let f : QuotMod a × QuotMod b → QuotMod (a * b) := fun p =>
    Quotient.liftOn₂' p.1 p.2 (fun x y => mkMod (a * b) (b * x + a * y))
      (fun x₁ y₁ x₂ y₂ hx hy => by
        have hda : a ∣ (x₁ - x₂) :=
          Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Quotient.sound' hx))
        have hdb : b ∣ (y₁ - y₂) :=
          Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Quotient.sound' hy))
        rw [mkMod_eq_iff]
        rcases hda with ⟨ka, hka⟩
        rcases hdb with ⟨kb, hkb⟩
        refine ⟨ka + kb, ?_⟩
        linear_combination b * hka + a * hkb)
  -- Inverse using Bezout coefficients r * a + s * b = 1: z ↦ (s * z mod a, r * z mod b).
  let r := hcop.choose
  let s := hcop.choose_spec.choose
  have hrs : r * a + s * b = 1 := hcop.choose_spec.choose_spec
  let g : QuotMod (a * b) → QuotMod a × QuotMod b := fun z =>
    Quotient.liftOn' z (fun w => (mkMod a (s * w), mkMod b (r * w))) (fun w₁ w₂ hw => by
      have hd : a * b ∣ (w₁ - w₂) :=
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Quotient.sound' hw))
      ext
      · change mkMod a (s * w₁) = mkMod a (s * w₂)
        rw [mkMod_eq_iff]
        rcases hd with ⟨k, hk⟩
        exact ⟨s * b * k, by linear_combination s * hk⟩
      · change mkMod b (r * w₁) = mkMod b (r * w₂)
        rw [mkMod_eq_iff]
        rcases hd with ⟨k, hk⟩
        exact ⟨r * a * k, by linear_combination r * hk⟩)
  refine ⟨f, g, fun ⟨x, y⟩ => ?_, fun z => ?_⟩
  · rcases Ideal.Quotient.mk_surjective x with ⟨u, rfl⟩
    rcases Ideal.Quotient.mk_surjective y with ⟨v, rfl⟩
    change (mkMod a (s * (b * u + a * v)), mkMod b (r * (b * u + a * v))) = (mkMod a u, mkMod b v)
    ext
    · change mkMod a (s * (b * u + a * v)) = mkMod a u
      rw [mkMod_eq_iff]
      exact ⟨s * v - r * u, by linear_combination u * hrs⟩
    · change mkMod b (r * (b * u + a * v)) = mkMod b v
      rw [mkMod_eq_iff]
      exact ⟨r * u - s * v, by linear_combination v * hrs⟩
  · rcases Ideal.Quotient.mk_surjective z with ⟨w, rfl⟩
    change mkMod (a * b) (b * (s * w) + a * (r * w)) = mkMod (a * b) w
    rw [mkMod_eq_iff]
    exact ⟨0, by linear_combination w * hrs⟩

lemma crtEquiv_apply {a b : EisensteinInt} (hcop : IsCoprime a b) (u v : EisensteinInt) :
    crtEquiv hcop (mkMod a u, mkMod b v) = mkMod (a * b) (b * u + a * v) := rfl

/-- **CRT multiplicativity of Gauss sums**:
`g(χ_{ab}^j) = g(χ_a^j) g(χ_b^j) χ_a(b)^j χ_b(a)^j` for coprime primary `a, b` not divisible by `2`. -/
theorem gaussSum_mul_of_coprime {a b : EisensteinInt} (ha : IsPrimary a) (hb : IsPrimary b)
    (h2a : ¬ (2 : EisensteinInt) ∣ a) (h2b : ¬ (2 : EisensteinInt) ∣ b)
    (hcop : IsCoprime a b) (j : ℤ) :
    gaussSum j (a * b) =
      gaussSum j a * gaussSum j b * (chi a b) ^ (j % 6).toNat * (chi b a) ^ (j % 6).toNat := by
  have hab : IsPrimary (a * b) := ha.mul hb
  have h2ab : ¬ (2 : EisensteinInt) ∣ (a * b) := by
    intro h
    have hprime2 : Prime (2 : EisensteinInt) := by
      have hassoc : Associated (-2 : EisensteinInt) 2 := ⟨-1, by simp⟩
      exact hassoc.prime_iff.mp prime_neg_two
    rcases hprime2.dvd_or_dvd h with h' | h'
    · exact h2a h'
    · exact h2b h'
  letI : Fintype (QuotMod a) := @Fintype.ofFinite _ (finite_quotMod ha.ne_zero)
  letI : Fintype (QuotMod b) := @Fintype.ofFinite _ (finite_quotMod hb.ne_zero)
  letI : Fintype (QuotMod (a * b)) := @Fintype.ofFinite _ (finite_quotMod hab.ne_zero)
  simp only [gaussSum, dif_pos (⟨hab, h2ab⟩ : IsPrimary (a * b) ∧ ¬ (2 : EisensteinInt) ∣ (a * b)),
    dif_pos (⟨ha, h2a⟩ : IsPrimary a ∧ ¬ (2 : EisensteinInt) ∣ a),
    dif_pos (⟨hb, h2b⟩ : IsPrimary b ∧ ¬ (2 : EisensteinInt) ∣ b)]
  rw [← Fintype.sum_equiv (crtEquiv hcop)
    (fun p : QuotMod a × QuotMod b =>
      chiPowModGen (a * b) j (crtEquiv hcop p) * eMod (a * b) (crtEquiv hcop p))
    (fun z => chiPowModGen (a * b) j z * eMod (a * b) z) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ (x : QuotMod a) (y : QuotMod b),
      chiPowModGen (a * b) j (crtEquiv hcop (x, y)) * eMod (a * b) (crtEquiv hcop (x, y)) =
        ((chi a b) ^ (j % 6).toNat * (chi b a) ^ (j % 6).toNat) *
          ((chiPowModGen a j x * eMod a x) * (chiPowModGen b j y * eMod b y)) := by
    intro x y
    rcases Ideal.Quotient.mk_surjective x with ⟨u, rfl⟩
    rcases Ideal.Quotient.mk_surjective y with ⟨v, rfl⟩
    rw [crtEquiv_apply, chiPowModGen_mk hab h2ab, chiPowModGen_mk ha h2a, chiPowModGen_mk hb h2b]
    -- Additive character splits: e((b*u + a*v)/(a*b)) = e(u/a) * e(v/b).
    have he : eMod (a * b) (mkMod (a * b) (b * u + a * v)) =
        eMod a (mkMod a u) * eMod b (mkMod b v) := by
      rw [eMod_mk hab.ne_zero, eMod_mk ha.ne_zero, eMod_mk hb.ne_zero]
      have ha0 : toComplex a ≠ 0 := fun h => ha.ne_zero (toComplex_injective (by simpa using h))
      have hb0 : toComplex b ≠ 0 := fun h => hb.ne_zero (toComplex_injective (by simpa using h))
      have hdiv : toComplex (b * u + a * v) / toComplex (a * b) =
          toComplex u / toComplex a + toComplex v / toComplex b := by
        rw [map_add, map_mul, map_mul, map_mul]
        field_simp [ha0, hb0]
      rw [hdiv, eAdd_add]
    rw [he]
    -- Coprimality: IsCoprime (a * b) (b * u + a * v) ↔ IsCoprime a u ∧ IsCoprime b v.
    have hcop_iff : IsCoprime (a * b) (b * u + a * v) ↔ IsCoprime a u ∧ IsCoprime b v := by
      rw [IsCoprime.mul_left_iff]
      constructor
      · rintro ⟨h1, h2⟩
        have h1' : IsCoprime a (b * u) := by
          rcases h1 with ⟨r, s, hrs⟩
          exact ⟨r + s * v, s, by linear_combination hrs⟩
        have h2' : IsCoprime b (a * v) := by
          rcases h2 with ⟨r, s, hrs⟩
          exact ⟨r + s * u, s, by linear_combination hrs⟩
        exact ⟨h1'.of_mul_right_right, h2'.of_mul_right_right⟩
      · rintro ⟨h1, h2⟩
        have h1' : IsCoprime a (b * u) := hcop.mul_right h1
        have h2' : IsCoprime b (a * v) := hcop.symm.mul_right h2
        constructor
        · rcases h1' with ⟨r, s, hrs⟩
          exact ⟨r - s * v, s, by linear_combination hrs⟩
        · rcases h2' with ⟨r, s, hrs⟩
          exact ⟨r - s * u, s, by linear_combination hrs⟩
    by_cases hcu : IsCoprime a u
    · by_cases hcv : IsCoprime b v
      · rw [if_pos (hcop_iff.mpr ⟨hcu, hcv⟩), if_pos hcu, if_pos hcv]
        have hchi_ab : chi (a * b) (b * u + a * v) =
            chi a b * chi b a * chi a u * chi b v := by
          rw [chi_mul_left ha hb,
            chi_congr ha h2a (show a ∣ (b * u + a * v - b * u) from ⟨v, by ring⟩),
            chi_congr hb h2b (show b ∣ (b * u + a * v - a * v) from ⟨u, by ring⟩),
            chi_mul_right ha h2a, chi_mul_right hb h2b]
          ring
        rw [hchi_ab, mul_pow, mul_pow, mul_pow]
        ring
      · rw [if_neg (fun h => hcv (hcop_iff.mp h).2), if_neg hcv]; ring
    · rw [if_neg (fun h => hcu (hcop_iff.mp h).1), if_neg hcu]; ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- **CRT multiplicativity of normalized Gauss sums**:
`γ_j(a b) = γ_j(a) γ_j(b) χ_a(b)^j χ_b(a)^j`. -/
theorem gamma_mul_of_coprime {a b : EisensteinInt} (ha : IsPrimary a) (hb : IsPrimary b)
    (h2a : ¬ (2 : EisensteinInt) ∣ a) (h2b : ¬ (2 : EisensteinInt) ∣ b)
    (hcop : IsCoprime a b) (j : ℤ) :
    gamma j (a * b) =
      gamma j a * gamma j b * (chi a b) ^ (j % 6).toNat * (chi b a) ^ (j % 6).toNat := by
  unfold gamma
  rw [normNat_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul,
    mul_inv, gaussSum_mul_of_coprime ha hb h2a h2b hcop j]
  ring

/-! ### 3. Squarefree primary Gauss-sum identities (`paper2.tex` \eqref{eq:gj}–\eqref{eq:crt-a}) -/

/-- Induction helper for squarefree primary elements coprime to `2`. -/
lemma eq_one_or_goodPrime_mul_coprime {n : EisensteinInt} (hn : IsSquarefreePrimary n)
    (h2 : ¬ (2 : EisensteinInt) ∣ n) :
    n = 1 ∨ ∃ p n', IsGoodPrime p ∧ IsSquarefreePrimary n' ∧ ¬ (2 : EisensteinInt) ∣ n' ∧
      IsCoprime p n' ∧ n = p * n' ∧ normNat n' < normNat n := by
  rcases eq_one_or_goodPrime_mul hn.1 h2 with rfl | ⟨p, n', hp, hn'_prim, h2n', rfl, hlt⟩
  · left; rfl
  · right
    have hnot_dvd : ¬ p ∣ n' := by
      intro hpn'
      have hp2 : p * p ∣ p * n' := mul_dvd_mul_left p hpn'
      exact hp.2.1.not_unit (hn.2 p hp2)
    have hcop : IsCoprime p n' := (irreducible_iff_prime.mpr hp.2.1).coprime_iff_not_dvd.mpr hnot_dvd
    have hn'_sf : Squarefree n' := (squarefree_mul_iff_of_isCoprime hcop).mp hn.2 |>.2
    exact ⟨p, n', hp, ⟨hn'_prim, hn'_sf⟩, h2n', hcop, rfl, hlt⟩

/-- `‖γ_j(n)‖ = 1` for every squarefree primary `n` coprime to `2` and `6 ∤ j`. -/
theorem norm_gamma_eq_one {n : EisensteinInt} (hn : IsSquarefreePrimary n)
    (h2 : ¬ (2 : EisensteinInt) ∣ n) {j : ℤ} (hj : j % 6 ≠ 0) :
    ‖gamma j n‖ = 1 := by
  induction hN : normNat n using Nat.strong_induction_on generalizing n with
  | h N ih =>
    rcases eq_one_or_goodPrime_mul_coprime hn h2 with rfl | ⟨p, n', hp, hn', h2n', hcop, rfl, hlt⟩
    · simp [gamma_one]
    · rw [gamma_mul_of_coprime hp.1 hn'.1 hp.2.2 h2n' hcop j,
        norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
        gamma_prime hp, norm_gammaPrime_eq_one hp hj,
        ih (normNat n') (hN ▸ hlt) hn' h2n' rfl,
        norm_chi_of_isCoprime hp.1 hp.2.2 hcop,
        norm_chi_of_isCoprime hn'.1 h2n' hcop.symm]
      simp

/-- **`γ_2(n)³ = μ(n) α(n)`** (`paper2.tex` \eqref{eq:gj}, first identity). -/
theorem gamma_two_cube {n : EisensteinInt} (hn : IsSquarefreePrimary n)
    (h2 : ¬ (2 : EisensteinInt) ∣ n) :
    (gamma 2 n) ^ 3 = (mu n : ℂ) * alpha n := by
  induction hN : normNat n using Nat.strong_induction_on generalizing n with
  | h N ih =>
    rcases eq_one_or_goodPrime_mul_coprime hn h2 with rfl | ⟨p, n', hp, hn', h2n', hcop, rfl, hlt⟩
    · simp [gamma_one, mu_one, alpha_one]
    · rw [gamma_mul_of_coprime hp.1 hn'.1 hp.2.2 h2n' hcop 2, mul_pow, mul_pow, mul_pow]
      have h6a : ((chi p n') ^ ((2 : ℤ) % 6).toNat) ^ 3 = 1 := by
        rw [show ((2 : ℤ) % 6).toNat = 2 by decide, ← pow_mul]
        exact chi_pow_six hp.1 hp.2.2 hcop
      have h6b : ((chi n' p) ^ ((2 : ℤ) % 6).toNat) ^ 3 = 1 := by
        rw [show ((2 : ℤ) % 6).toNat = 2 by decide, ← pow_mul]
        exact chi_pow_six hn'.1 h2n' hcop.symm
      rw [h6a, h6b, mul_one, mul_one, gamma_prime hp, gammaPrime_two_cube hp,
        ih (normNat n') (hN ▸ hlt) hn' h2n' rfl,
        mu_mul_of_coprime hp.1 hn'.1 hcop, mu_prime hp.1 hp.2.1, alpha_mul]
      push_cast; ring

/-- **`γ_1(n) γ_2(n) = μ(n) α(n) G_arith(n)`** (`paper2.tex` \eqref{eq:gj}, second identity). -/
theorem gamma_one_mul_two {n : EisensteinInt} (hn : IsSquarefreePrimary n)
    (h2 : ¬ (2 : EisensteinInt) ∣ n) :
    gamma 1 n * gamma 2 n = (mu n : ℂ) * alpha n * G_arith n := by
  induction hN : normNat n using Nat.strong_induction_on generalizing n with
  | h N ih =>
    rcases eq_one_or_goodPrime_mul_coprime hn h2 with rfl | ⟨p, n', hp, hn', h2n', hcop, rfl, hlt⟩
    · simp [gamma_one, mu_one, alpha_one, G_arith, chi_one]
    · rw [gamma_mul_of_coprime hp.1 hn'.1 hp.2.2 h2n' hcop 1,
        gamma_mul_of_coprime hp.1 hn'.1 hp.2.2 h2n' hcop 2]
      have hG_mul : G_arith (p * n') =
          G_arith p * G_arith n' * (chi p n') ^ 3 * (chi n' p) ^ 3 := by
        unfold G_arith
        rw [chi_mul_left hp.1 hn'.1, map_mul, gamma_mul_of_coprime hp.1 hn'.1 hp.2.2 h2n' hcop 3]
        simp only [show ((3 : ℤ) % 6).toNat = 3 by decide]
        ring
      have hp_eq : gamma 1 p * gamma 2 p = -alpha p * G_arith p := by
        rw [gamma_prime hp, gamma_prime hp, gammaPrime_one_mul_two hp]
        unfold G_arith
        rw [chi_prime hp, gamma_prime hp]
      have hih := ih (normNat n') (hN ▸ hlt) hn' h2n' rfl
      rw [hG_mul, mu_mul_of_coprime hp.1 hn'.1 hcop, mu_prime hp.1 hp.2.1, alpha_mul]
      simp only [show ((1 : ℤ) % 6).toNat = 1 by decide,
        show ((2 : ℤ) % 6).toNat = 2 by decide, pow_one]
      calc gamma 1 p * gamma 1 n' * chi p n' * chi n' p *
            (gamma 2 p * gamma 2 n' * chi p n' ^ 2 * chi n' p ^ 2)
          = (gamma 1 p * gamma 2 p) * (gamma 1 n' * gamma 2 n') *
            chi p n' ^ 3 * chi n' p ^ 3 := by ring
        _ = (-alpha p * G_arith p) * ((mu n' : ℂ) * alpha n' * G_arith n') *
            chi p n' ^ 3 * chi n' p ^ 3 := by rw [hp_eq, hih]
        _ = ↑((-1 : ℤ) * mu n') * (alpha p * alpha n') *
            (G_arith p * G_arith n' * chi p n' ^ 3 * chi n' p ^ 3) := by push_cast; ring

/-- **`γ_1(n) γ_{-1}(n) = χ_n(-1)`** (`paper2.tex` \eqref{eq:g}, second identity). -/
theorem gamma_one_mul_neg_one {n : EisensteinInt} (hn : IsSquarefreePrimary n)
    (h2 : ¬ (2 : EisensteinInt) ∣ n) :
    gamma 1 n * gamma (-1) n = chi n (-1) := by
  induction hN : normNat n using Nat.strong_induction_on generalizing n with
  | h N ih =>
    rcases eq_one_or_goodPrime_mul_coprime hn h2 with rfl | ⟨p, n', hp, hn', h2n', hcop, rfl, hlt⟩
    · simp [gamma_one, chi_one]
    · rw [gamma_mul_of_coprime hp.1 hn'.1 hp.2.2 h2n' hcop 1,
        gamma_mul_of_coprime hp.1 hn'.1 hp.2.2 h2n' hcop (-1), chi_mul_left hp.1 hn'.1]
      have h6a : chi p n' * (chi p n') ^ 5 = 1 := by
        rw [← pow_succ']; exact chi_pow_six hp.1 hp.2.2 hcop
      have h6b : chi n' p * (chi n' p) ^ 5 = 1 := by
        rw [← pow_succ']; exact chi_pow_six hn'.1 h2n' hcop.symm
      have hp_eq : gamma 1 p * gamma (-1) p = chi p (-1) := by
        rw [gamma_prime hp, gamma_prime hp, gammaPrime_mul_neg hp (by norm_num), chi_prime hp,
          ← map_one (mkMod p), ← map_neg, chiPowMod_mk hp]
        have h1' : ¬ p ∣ (-1 : EisensteinInt) := fun h =>
          hp.2.1.not_unit (isUnit_of_dvd_unit h isUnit_one.neg)
        rw [if_neg h1']; simp
      have hih := ih (normNat n') (hN ▸ hlt) hn' h2n' rfl
      simp only [show ((1 : ℤ) % 6).toNat = 1 by decide,
        show ((-1 : ℤ) % 6).toNat = 5 by decide, pow_one]
      calc gamma 1 p * gamma 1 n' * chi p n' * chi n' p *
            (gamma (-1) p * gamma (-1) n' * chi p n' ^ 5 * chi n' p ^ 5)
          = (gamma 1 p * gamma (-1) p) * (gamma 1 n' * gamma (-1) n') *
            (chi p n' * chi p n' ^ 5) * (chi n' p * chi n' p ^ 5) := by ring
        _ = chi p (-1) * chi n' (-1) := by rw [hp_eq, hih, h6a, h6b, mul_one, mul_one]

/-- **`conj(α(n)) γ_2(n) γ_1(n) = μ(n) G_arith(n)`** (`paper2.tex` \eqref{eq:convert1}). -/
theorem convert1 {n : EisensteinInt} (hn : IsSquarefreePrimary n)
    (h2 : ¬ (2 : EisensteinInt) ∣ n) :
    starRingEnd ℂ (alpha n) * gamma 2 n * gamma 1 n = (mu n : ℂ) * G_arith n := by
  have h := gamma_one_mul_two hn h2
  calc starRingEnd ℂ (alpha n) * gamma 2 n * gamma 1 n
      = starRingEnd ℂ (alpha n) * (gamma 1 n * gamma 2 n) := by ring
    _ = starRingEnd ℂ (alpha n) * ((mu n : ℂ) * alpha n * G_arith n) := by rw [h]
    _ = (mu n : ℂ) * (starRingEnd ℂ (alpha n) * alpha n) * G_arith n := by ring
    _ = (mu n : ℂ) * G_arith n := by rw [alpha_mul_conj_alpha hn.1.ne_zero, mul_one]

lemma norm_G_arith_eq_one {n : EisensteinInt} (hn : IsSquarefreePrimary n)
    (h2 : ¬ (2 : EisensteinInt) ∣ n) : ‖G_arith n‖ = 1 := by
  unfold G_arith
  rw [norm_mul, Complex.norm_conj, norm_gamma_eq_one hn h2 (by norm_num), mul_one]
  have hcop4 : IsCoprime n 4 := by
    have hprime2 : Prime (2 : EisensteinInt) := by
      have hassoc : Associated (-2 : EisensteinInt) 2 := ⟨-1, by simp⟩
      exact hassoc.prime_iff.mp prime_neg_two
    have hcop2 : IsCoprime n 2 :=
      ((irreducible_iff_prime.mpr hprime2).coprime_iff_not_dvd.mpr h2).symm
    have h4 : (4 : EisensteinInt) = 2 * 2 := by decide
    rw [h4]; exact hcop2.mul_right hcop2
  exact norm_chi_of_isCoprime hn.1 h2 hcop4

/-- **`μ(n) γ_{-1}(n) = χ_n(-1) G_arith(n)⁻¹ conj(α(n)) γ_2(n)`** (`paper2.tex` \eqref{eq:convert2}). -/
theorem convert2 {n : EisensteinInt} (hn : IsSquarefreePrimary n)
    (h2 : ¬ (2 : EisensteinInt) ∣ n) :
    (mu n : ℂ) * gamma (-1) n =
      chi n (-1) * (G_arith n)⁻¹ * starRingEnd ℂ (alpha n) * gamma 2 n := by
  have hc1 := convert1 hn h2
  have h1m := gamma_one_mul_neg_one hn h2
  have hmu_sq : (mu n : ℂ) ^ 2 = 1 := by
    have hmu_pm : mu n = 1 ∨ mu n = -1 := by
      unfold mu
      rw [if_pos hn]
      by_cases he : Even (omegaPrimeCount n)
      · left; exact he.neg_one_pow
      · right; exact (Nat.not_even_iff_odd.mp he).neg_one_pow
    rcases hmu_pm with h | h <;> rw [h] <;> norm_num
  have hG_ne : G_arith n ≠ 0 := by
    intro h; have := norm_G_arith_eq_one hn h2; rw [h, norm_zero] at this; norm_num at this
  have hmul : G_arith n * ((mu n : ℂ) * gamma (-1) n) =
      G_arith n * (chi n (-1) * (G_arith n)⁻¹ * starRingEnd ℂ (alpha n) * gamma 2 n) := by
    calc G_arith n * ((mu n : ℂ) * gamma (-1) n)
        = ((mu n : ℂ) * G_arith n) * gamma (-1) n := by ring
      _ = (starRingEnd ℂ (alpha n) * gamma 2 n * gamma 1 n) * gamma (-1) n := by rw [← hc1]
      _ = starRingEnd ℂ (alpha n) * gamma 2 n * (gamma 1 n * gamma (-1) n) := by ring
      _ = starRingEnd ℂ (alpha n) * gamma 2 n * chi n (-1) := by rw [h1m]
      _ = (G_arith n * (G_arith n)⁻¹) * (chi n (-1) * starRingEnd ℂ (alpha n) * gamma 2 n) := by
          rw [mul_inv_cancel₀ hG_ne, one_mul]; ring
      _ = G_arith n * (chi n (-1) * (G_arith n)⁻¹ * starRingEnd ℂ (alpha n) * gamma 2 n) := by ring
  exact mul_left_cancel₀ hG_ne hmul

/-- **`a_ξ(a b) = a_ξ(a) a_ξ(b) χ_b(a)⁴`** (`paper2.tex` \eqref{eq:crt-a}). -/
theorem a_xi_mul_of_coprime {m a b : EisensteinInt} (ξ : RayClassChar m)
    (ha : IsPrimary a) (hb : IsPrimary b)
    (h2a : ¬ (2 : EisensteinInt) ∣ a) (h2b : ¬ (2 : EisensteinInt) ∣ b)
    (hcop : IsCoprime a b) :
    a_xi ξ (a * b) = a_xi ξ a * a_xi ξ b * (chi b a) ^ 4 := by
  unfold a_xi
  rw [alpha_mul, map_mul, gamma_mul_of_coprime ha hb h2a h2b hcop 2, ξ.eval_mul]
  simp only [show ((2 : ℤ) % 6).toNat = 2 by decide]
  have hrecip : (chi a b) ^ 2 = (chi b a) ^ 2 := cubicSym_symm ha hb h2a h2b hcop
  rw [hrecip]
  ring

end EisensteinInt
end QuasiRiemannHypothesis
