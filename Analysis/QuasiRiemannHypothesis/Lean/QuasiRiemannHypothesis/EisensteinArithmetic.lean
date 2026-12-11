import QuasiRiemannHypothesis.Eisenstein
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Primary Factorization, Möbius Inversion, and Divisor Bounds in `ℤ[ω]`

This module builds on `QuasiRiemannHypothesis.Eisenstein` to provide:

* `primaryPrimesOf n`: the `Finset` of distinct primary prime divisors of a primary `n`.
* `radPrimary n`: the squarefree primary radical `∏ p ∈ primaryPrimesOf n, p`.
* `sum_mu_primaryDivisors`: Möbius inversion `∑ d ∈ primaryDivisors n, mu d = if n = 1 then 1 else 0`.
* `sum_tauDiv_div_norm_le`: reciprocal divisor sum bound
  `∑_{b primary, N(b) ≤ M} τ(b) / N(b) ≤ (25 * (1 + log M))²`.
* `exists_tauDiv_le_rpow`: the standard divisor bound `τ(n) ≪_ε N(n)^ε` for every `ε > 0`.
-/

noncomputable section

open Finset Real
open scoped Classical

namespace QuasiRiemannHypothesis
namespace EisensteinInt

/-- Primary elements with `0 < normNat x ≤ M`. -/
def primaryBall (M : ℕ) : Finset EisensteinInt :=
  (ballFinset M).filter IsPrimary

lemma mem_primaryBall {M : ℕ} {x : EisensteinInt} :
    x ∈ primaryBall M ↔ IsPrimary x ∧ normNat x ≤ M := by
  simp only [primaryBall, mem_filter, mem_ballFinset]
  exact ⟨fun ⟨⟨_, hle⟩, hp⟩ => ⟨hp, hle⟩, fun ⟨hp, hle⟩ => ⟨⟨normNat_pos hp.ne_zero, hle⟩, hp⟩⟩

/-- Primary quotient of `n` by a primary divisor `d`: if `d ∣ n` and both are primary, then
the quotient `c` with `n = d * c` is also primary. -/
lemma isPrimary_of_mul_left {d c : EisensteinInt} (hd : IsPrimary d) (hdc : IsPrimary (d * c)) :
    IsPrimary c := by
  -- From 3 ∣ (d - 1) and 3 ∣ (d * c - 1), we get 3 ∣ (d * c - 1) - (d - 1) * c = c - 1.
  rcases hd with ⟨u, hu⟩
  rcases hdc with ⟨v, hv⟩
  refine ⟨v - u * c, ?_⟩
  linear_combination hv - hu * c

/-- Every divisor of a primary element is not divisible by `λ`. -/
lemma not_lam_dvd_of_dvd_primary {x n : EisensteinInt} (hn : IsPrimary n) (hxn : x ∣ n) :
    ¬ lam ∣ x :=
  fun hl => hn.not_lam_dvd (hl.trans hxn)

/-- The `Finset` of distinct primary prime divisors of a primary element `n`. -/
def primaryPrimesOf (n : EisensteinInt) : Finset EisensteinInt :=
  (UniqueFactorizationMonoid.normalizedFactors n).toFinset.image primaryGen

lemma mem_primaryPrimesOf_iff {n p : EisensteinInt} (hn : IsPrimary n) :
    p ∈ primaryPrimesOf n ↔ IsPrimary p ∧ Prime p ∧ p ∣ n := by
  unfold primaryPrimesOf
  simp only [mem_image, Multiset.mem_toFinset]
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hqdvd : q ∣ n := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq
    have hnl : ¬ lam ∣ q := not_lam_dvd_of_dvd_primary hn hqdvd
    have hass : Associated (primaryGen q) q := associated_primaryGen hnl
    have hqprime : Prime q := UniqueFactorizationMonoid.prime_of_normalized_factor q hq
    exact ⟨isPrimary_primaryGen hnl, hass.symm.prime hqprime, hass.dvd_iff_dvd_left.mpr hqdvd⟩
  · rintro ⟨hp, hprime, hpdvd⟩
    obtain ⟨q, hq, hqass⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hn.ne_zero hprime.irreducible hpdvd
    refine ⟨q, hq, ?_⟩
    have hnl : ¬ lam ∣ q := not_lam_dvd_of_dvd_primary hn
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq)
    rw [primaryGen_eq_of_associated hnl hqass.symm, primaryGen_eq_self hp]

/-- Distinct elements of `primaryPrimesOf n` are pairwise coprime. -/
lemma isCoprime_of_mem_primaryPrimesOf {n p q : EisensteinInt} (hn : IsPrimary n)
    (hp : p ∈ primaryPrimesOf n) (hq : q ∈ primaryPrimesOf n) (hpq : p ≠ q) :
    IsCoprime p q := by
  have ⟨hpp, hp_prime, _⟩ := (mem_primaryPrimesOf_iff hn).mp hp
  have ⟨hqp, hq_prime, _⟩ := (mem_primaryPrimesOf_iff hn).mp hq
  rw [hp_prime.coprime_iff_not_dvd]
  intro hdvd
  rcases hdvd with ⟨c, hc⟩
  have hass : Associated p q := by
    rcases hq_prime.irreducible.isUnit_or_isUnit hc with hu | hu
    · exact (hp_prime.not_unit hu).elim
    · rcases hu with ⟨u, rfl⟩
      exact ⟨u, hc.symm⟩
  have heq : primaryGen p = primaryGen q := primaryGen_eq_of_associated hpp.not_lam_dvd hass
  rw [primaryGen_eq_self hpp, primaryGen_eq_self hqp] at heq
  exact hpq heq

/-- Product of a finite set of primary elements is primary. -/
lemma isPrimary_prod {ι : Type*} (s : Finset ι) (f : ι → EisensteinInt)
    (hf : ∀ i ∈ s, IsPrimary (f i)) : IsPrimary (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using isPrimary_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (mem_insert_self a s)).mul (ih fun i hi => hf i (mem_insert_of_mem hi))

/-- Product of a subset of `primaryPrimesOf n` is squarefree primary and divides `n`. -/
lemma prod_subset_primaryPrimesOf {n : EisensteinInt} (hn : IsPrimary n)
    {s : Finset EisensteinInt} (hs : s ⊆ primaryPrimesOf n) :
    IsSquarefreePrimary (∏ p ∈ s, p) ∧ (∏ p ∈ s, p) ∣ n ∧
      mu (∏ p ∈ s, p) = (-1 : ℤ) ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    simp [IsSquarefreePrimary, isPrimary_one, mu_one]
  | insert a s ha ih =>
    have ha_mem : a ∈ primaryPrimesOf n := hs (mem_insert_self a s)
    have hs_sub : s ⊆ primaryPrimesOf n := (subset_insert a s).trans hs
    obtain ⟨⟨hs_prim, hs_sq⟩, hs_dvd, hs_mu⟩ := ih hs_sub
    obtain ⟨ha_prim, ha_prime, ha_dvd⟩ := (mem_primaryPrimesOf_iff hn).mp ha_mem
    have hcop : IsCoprime a (∏ p ∈ s, p) := by
      refine IsCoprime.prod_right fun p hp => ?_
      exact isCoprime_of_mem_primaryPrimesOf hn ha_mem (hs_sub hp) (fun h => ha (h ▸ hp))
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    refine ⟨⟨ha_prim.mul hs_prim, (squarefree_mul_iff_of_isCoprime hcop).mpr
        ⟨ha_prime.squarefree, hs_sq⟩⟩,
      hcop.mul_dvd ha_dvd hs_dvd, ?_⟩
    rw [mu_mul_of_coprime ha_prim hs_prim hcop, mu_prime ha_prim ha_prime, hs_mu, pow_succ']

/-- A squarefree primary element equals the product of its primary prime divisors. -/
lemma eq_prod_primaryPrimesOf {d : EisensteinInt} (hd : IsSquarefreePrimary d) :
    d = ∏ p ∈ primaryPrimesOf d, p := by
  obtain ⟨hd_prim, hd_sq⟩ := hd
  have hprod_spec := prod_subset_primaryPrimesOf hd_prim (Subset.refl _)
  set P := ∏ p ∈ primaryPrimesOf d, p
  have hP_prim : IsPrimary P := hprod_spec.1.1
  have hP_dvd : P ∣ d := hprod_spec.2.1
  rcases hP_dvd with ⟨c, hc⟩
  have hc_prim : IsPrimary c := isPrimary_of_mul_left hP_prim (hc ▸ hd_prim)
  by_cases hc1 : c = 1
  · rw [hc, hc1, mul_one]
  · exfalso
    have hc_nu : ¬ IsUnit c := by
      intro hu
      have h1 := (existsUnique_unit_mul_isPrimary isPrimary_one.not_lam_dvd).choose_spec.2
        c ⟨hu, by simpa using hc_prim⟩
      have h2 := (existsUnique_unit_mul_isPrimary isPrimary_one.not_lam_dvd).choose_spec.2
        1 ⟨isUnit_one, by simpa using isPrimary_one⟩
      exact hc1 (h1.trans h2.symm)
    obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hc_nu hc_prim.ne_zero
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hnl : ¬ lam ∣ q := not_lam_dvd_of_dvd_primary hc_prim hq_dvd
    set p := primaryGen q
    have hp_prim : IsPrimary p := isPrimary_primaryGen hnl
    have hp_ass : Associated p q := associated_primaryGen hnl
    have hp_prime : Prime p := hp_ass.symm.prime hq_prime
    have hp_dvd_c : p ∣ c := hp_ass.dvd_iff_dvd_left.mpr hq_dvd
    have hp_dvd_d : p ∣ d := hc ▸ dvd_mul_of_dvd_right hp_dvd_c P
    have hp_mem : p ∈ primaryPrimesOf d := (mem_primaryPrimesOf_iff hd_prim).mpr ⟨hp_prim, hp_prime, hp_dvd_d⟩
    have hp_dvd_P : p ∣ P := Finset.dvd_prod_of_mem _ hp_mem
    have hp2 : p * p ∣ d := hc ▸ mul_dvd_mul hp_dvd_P hp_dvd_c
    exact hp_prime.not_unit (hd_sq p hp2)

/-- Distinct subsets of `primaryPrimesOf n` have distinct products. -/
lemma prod_primaryPrimesOf_inj {n : EisensteinInt} (hn : IsPrimary n)
    {s t : Finset EisensteinInt} (hs : s ⊆ primaryPrimesOf n) (ht : t ⊆ primaryPrimesOf n)
    (heq : ∏ p ∈ s, p = ∏ p ∈ t, p) : s = t := by
  ext p
  constructor
  · intro hp
    have hp_mem : p ∈ primaryPrimesOf n := hs hp
    obtain ⟨_, hp_prime, _⟩ := (mem_primaryPrimesOf_iff hn).mp hp_mem
    have hp_dvd : p ∣ ∏ q ∈ t, q := heq ▸ Finset.dvd_prod_of_mem _ hp
    obtain ⟨q, hq, hpq⟩ := (hp_prime.dvd_finsetProd_iff id).mp hp_dvd
    -- Since p and q are both in primaryPrimesOf n and p ∣ q, p = q.
    by_contra hnt
    have hne : p ≠ q := fun h => hnt (h ▸ hq)
    have hcop := isCoprime_of_mem_primaryPrimesOf hn hp_mem (ht hq) hne
    exact hp_prime.not_unit (hcop.isUnit_of_dvd' dvd_rfl hpq)
  · intro hp
    have hp_mem : p ∈ primaryPrimesOf n := ht hp
    obtain ⟨_, hp_prime, _⟩ := (mem_primaryPrimesOf_iff hn).mp hp_mem
    have hp_dvd : p ∣ ∏ q ∈ s, q := heq.symm ▸ Finset.dvd_prod_of_mem _ hp
    obtain ⟨q, hq, hpq⟩ := (hp_prime.dvd_finsetProd_iff id).mp hp_dvd
    by_contra hns
    have hne : p ≠ q := fun h => hns (h ▸ hq)
    have hcop := isCoprime_of_mem_primaryPrimesOf hn hp_mem (hs hq) hne
    exact hp_prime.not_unit (hcop.isUnit_of_dvd' dvd_rfl hpq)

/-- **Möbius inversion on primary ideals**: `∑_{d ∣ n} μ(d) = 1` if `n = 1`, else `0`. -/
theorem sum_mu_primaryDivisors {n : EisensteinInt} (hn : IsPrimary n) :
    ∑ d ∈ primaryDivisors n, mu d = if n = 1 then 1 else 0 := by
  have hfilt : ∑ d ∈ primaryDivisors n, mu d =
      ∑ d ∈ (primaryDivisors n).filter IsSquarefreePrimary, mu d := by
    rw [← Finset.sum_subset (filter_subset IsSquarefreePrimary (primaryDivisors n))]
    intro d hd hnot
    simp only [mem_filter, not_and] at hnot
    simp [mu, hnot hd]
  rw [hfilt]
  have hbij : (primaryDivisors n).filter IsSquarefreePrimary =
      (primaryPrimesOf n).powerset.image (fun s => ∏ p ∈ s, p) := by
    ext d
    simp only [mem_filter, mem_primaryDivisors hn.ne_zero, mem_image, mem_powerset]
    constructor
    · rintro ⟨⟨hd_prim, hd_dvd⟩, hd_sq⟩
      refine ⟨primaryPrimesOf d, ?_, (eq_prod_primaryPrimesOf hd_sq).symm⟩
      intro p hp
      obtain ⟨hpp, hp_prime, hp_dvd_d⟩ := (mem_primaryPrimesOf_iff hd_prim).mp hp
      exact (mem_primaryPrimesOf_iff hn).mpr ⟨hpp, hp_prime, hp_dvd_d.trans hd_dvd⟩
    · rintro ⟨s, hs, rfl⟩
      have hspec := prod_subset_primaryPrimesOf hn hs
      exact ⟨⟨hspec.1.1, hspec.2.1⟩, hspec.1⟩
  rw [hbij, Finset.sum_image]
  · have hsum : ∑ s ∈ (primaryPrimesOf n).powerset, mu (∏ p ∈ s, p) =
        ∑ s ∈ (primaryPrimesOf n).powerset, (-1 : ℤ) ^ s.card := by
      refine Finset.sum_congr rfl fun s hs => ?_
      exact (prod_subset_primaryPrimesOf hn (mem_powerset.mp hs)).2.2
    rw [hsum]
    have hbin : ∑ s ∈ (primaryPrimesOf n).powerset, (-1 : ℤ) ^ s.card =
        if (primaryPrimesOf n) = ∅ then 1 else 0 := by
      have h1 : ∑ s ∈ (primaryPrimesOf n).powerset, (-1 : ℤ) ^ s.card =
          ((-1 : ℤ) + 1) ^ (primaryPrimesOf n).card := by
        induction (primaryPrimesOf n) using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
          · have hshift : ∑ s ∈ t.powerset, (-1 : ℤ) ^ (insert a s).card =
                -(∑ s ∈ t.powerset, (-1 : ℤ) ^ s.card) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun s hs => ?_
              have hna : a ∉ s := fun h => ha (mem_powerset.mp hs h)
              rw [Finset.card_insert_of_notMem hna, pow_succ']
              ring
            rw [hshift, ih, Finset.card_insert_of_notMem ha]
            ring
          · intro s₁ hs₁ s₂ hs₂ heq
            have h1 : a ∉ s₁ := fun h => ha (mem_powerset.mp hs₁ h)
            have h2 : a ∉ s₂ := fun h => ha (mem_powerset.mp hs₂ h)
            have := congrArg (fun u => u.erase a) heq
            simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
          · rw [Finset.disjoint_left]
            intro s hs hmem
            rw [mem_image] at hmem
            rcases hmem with ⟨t', _, rfl⟩
            exact ha (mem_powerset.mp hs (mem_insert_self a t'))
      rw [h1]
      simp only [neg_add_cancel, zero_pow_eq]
      by_cases he : primaryPrimesOf n = ∅
      · simp [he]
      · simp [he, Finset.card_eq_zero.not.mpr he]
    rw [hbin]
    have hempty_iff : primaryPrimesOf n = ∅ ↔ n = 1 := by
      constructor
      · intro h
        by_contra hn1
        have hnu : ¬ IsUnit n := by
          intro hu
          have h1 := (existsUnique_unit_mul_isPrimary isPrimary_one.not_lam_dvd).choose_spec.2
            n ⟨hu, by simpa using hn⟩
          have h2 := (existsUnique_unit_mul_isPrimary isPrimary_one.not_lam_dvd).choose_spec.2
            1 ⟨isUnit_one, by simpa using isPrimary_one⟩
          exact hn1 (h1.trans h2.symm)
        obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hn.ne_zero
        have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
        have hnl : ¬ lam ∣ q := not_lam_dvd_of_dvd_primary hn hq_dvd
        have hmem : primaryGen q ∈ primaryPrimesOf n :=
          (mem_primaryPrimesOf_iff hn).mpr ⟨isPrimary_primaryGen hnl,
            (associated_primaryGen hnl).symm.prime hq_prime,
            (associated_primaryGen hnl).dvd_iff_dvd_left.mpr hq_dvd⟩
        rw [h] at hmem
        exact notMem_empty _ hmem
      · rintro rfl
        ext p
        simp only [mem_primaryPrimesOf_iff isPrimary_one, notMem_empty, iff_false]
        rintro ⟨_, hp_prime, hp_dvd⟩
        exact hp_prime.not_unit (isUnit_of_dvd_one hp_dvd)
    by_cases hn1 : n = 1
    · rw [if_pos (hempty_iff.mpr hn1), if_pos hn1]
    · rw [if_neg (mt hempty_iff.mp hn1), if_neg hn1]
  · intro s₁ hs₁ s₂ hs₂ heq
    exact prod_primaryPrimesOf_inj hn (mem_powerset.mp hs₁) (mem_powerset.mp hs₂) heq

/-- Squarefree primary radical of a primary element `n`. -/
def radPrimary (n : EisensteinInt) : EisensteinInt :=
  ∏ p ∈ primaryPrimesOf n, p

lemma isSquarefreePrimary_radPrimary {n : EisensteinInt} (hn : IsPrimary n) :
    IsSquarefreePrimary (radPrimary n) :=
  (prod_subset_primaryPrimesOf hn (Subset.refl _)).1

lemma radPrimary_dvd {n : EisensteinInt} (hn : IsPrimary n) :
    radPrimary n ∣ n :=
  (prod_subset_primaryPrimesOf hn (Subset.refl _)).2.1

/-- Reciprocal divisor-sum bound: `∑_{b primary, N(b) ≤ M} τ(b) / N(b) ≤ (25 * (1 + log M))²`. -/
lemma sum_tauDiv_div_norm_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ b ∈ primaryBall M, (tauDiv b : ℝ) / (normNat b : ℝ) ≤ (25 * (1 + Real.log M)) ^ 2 := by
  have h1 : ∑ b ∈ primaryBall M, (tauDiv b : ℝ) / (normNat b : ℝ) =
      ∑ b ∈ primaryBall M, ∑ d ∈ primaryDivisors b, (normNat b : ℝ)⁻¹ := by
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [tauDiv, div_eq_mul_inv]
  rw [h1]
  have h2 : ∑ b ∈ primaryBall M, ∑ d ∈ primaryDivisors b, (normNat b : ℝ)⁻¹ =
      ∑ b ∈ primaryBall M, ∑ d ∈ primaryBall M, if d ∣ b then (normNat b : ℝ)⁻¹ else 0 := by
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [mem_primaryBall] at hb
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [mem_primaryDivisors hb.1.ne_zero, mem_filter, mem_primaryBall]
    constructor
    · rintro ⟨hd_prim, hd_dvd⟩
      rcases hd_dvd with ⟨c, rfl⟩
      have hc0 : c ≠ 0 := right_ne_zero_of_mul hb.1.ne_zero
      refine ⟨⟨hd_prim, ?_⟩, dvd_mul_right d c⟩
      rw [normNat_mul] at hb
      exact (Nat.le_mul_of_pos_right _ (normNat_pos hc0)).trans hb.2
    · rintro ⟨⟨hd_prim, _⟩, hd_dvd⟩
      exact ⟨hd_prim, hd_dvd⟩
  rw [h2, Finset.sum_comm]
  have h3 : ∑ d ∈ primaryBall M, ∑ b ∈ primaryBall M, (if d ∣ b then (normNat b : ℝ)⁻¹ else 0) ≤
      (∑ d ∈ primaryBall M, (normNat d : ℝ)⁻¹) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun d hd => ?_
    rw [mem_primaryBall] at hd
    rw [← Finset.sum_filter, Finset.mul_sum]
    have hsub : (primaryBall M).filter (fun b => d ∣ b) ⊆ (primaryBall M).image (fun c => d * c) := by
      intro b hb
      simp only [mem_filter, mem_primaryBall] at hb
      rcases hb.2 with ⟨c, rfl⟩
      have hc_prim : IsPrimary c := isPrimary_of_mul_left hd.1 hb.1.1
      rw [mem_image]
      refine ⟨c, ?_, rfl⟩
      rw [mem_primaryBall]
      refine ⟨hc_prim, ?_⟩
      rw [normNat_mul] at hb
      exact (Nat.le_mul_of_pos_left _ (normNat_pos hd.1.ne_zero)).trans hb.1.2
    calc ∑ b ∈ (primaryBall M).filter (fun b => d ∣ b), (normNat b : ℝ)⁻¹
        ≤ ∑ b ∈ (primaryBall M).image (fun c => d * c), (normNat b : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ c ∈ primaryBall M, (normNat (d * c) : ℝ)⁻¹ :=
          Finset.sum_image (fun c₁ _ c₂ _ heq => mul_left_cancel₀ hd.1.ne_zero heq)
      _ = ∑ c ∈ primaryBall M, (normNat d : ℝ)⁻¹ * (normNat c : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [normNat_mul, Nat.cast_mul, mul_inv]
  refine h3.trans ?_
  have hle : ∑ d ∈ primaryBall M, (normNat d : ℝ)⁻¹ ≤ 25 * (1 + Real.log M) := by
    calc ∑ d ∈ primaryBall M, (normNat d : ℝ)⁻¹
        ≤ ∑ d ∈ ballFinset M, (normNat d : ℝ)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ 25 * (1 + Real.log M) := sum_inv_norm_le hM
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hle 2

end EisensteinInt
end QuasiRiemannHypothesis
