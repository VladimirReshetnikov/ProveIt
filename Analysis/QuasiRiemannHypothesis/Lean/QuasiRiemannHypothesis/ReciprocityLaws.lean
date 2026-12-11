import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.FieldTheory.Finite.Basic
import QuasiRiemannHypothesis.CubicReciprocity

/-!
# Eisenstein Cubic Reciprocity and Composite Gauss-Sum Identities

This module proves Eisenstein's cubic reciprocity law and its supplementary law for `2`,
then extends the prime Gauss–Jacobi identities of `CubicReciprocity.lean` to squarefree
primary moduli via the Chinese Remainder Theorem (`paper2.tex`, Lemma 3.1 / Appendix A.1):

* `cubicSym_symm_of_coprime_norm`: `cubicSym p q = cubicSym q p` for good primary primes `p, q`
  with `Nat.Coprime (normNat p) (normNat q)`, via Frobenius in `AddMonoidAlgebra (QuotMod q) (QuotMod p)`.
* `cubicCharInt_two_mod_two`: `sexticSym 4 p = cubicSym p 2` is the unique cube root of unity
  congruent to `p (mod 2)`.
* `cubicSym_conj_self`: `cubicSym p (conj p) = 1` for split good primary primes `p`.
* `cubicSym_prime_symm`: `cubicSym p q = cubicSym q p` for all distinct good primary primes `p, q`.
* `cubicSym_symm`: `cubicSym a b = cubicSym b a` for all coprime primary `a, b` prime to `6`.
-/

noncomputable section

open Complex Real Finset
open scoped Classical

namespace QuasiRiemannHypothesis
namespace EisensteinInt

/-! ### 0. Small algebraic helpers -/

lemma normNat_dvd_of_dvd {x y : EisensteinInt} (h : x ∣ y) : normNat x ∣ normNat y := by
  rcases h with ⟨c, rfl⟩
  rw [normNat_mul]
  exact dvd_mul_right _ _

lemma normNat_eq_of_associated {x y : EisensteinInt} (h : Associated x y) :
    normNat x = normNat y := by
  rcases h with ⟨u, rfl⟩
  rw [normNat_mul, isUnit_iff_normNat_eq_one.mp u.isUnit, mul_one]

lemma conj_sub (x y : EisensteinInt) : conj (x - y) = conj x - conj y := by
  ext <;> simp <;> ring

lemma conj_pow (x : EisensteinInt) (n : ℕ) : conj (x ^ n) = (conj x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

lemma conj_natCast (n : ℕ) : conj (n : EisensteinInt) = (n : EisensteinInt) := by
  ext <;> simp

lemma conj_ofNat (n : ℕ) [n.AtLeastTwo] :
    conj (OfNat.ofNat n : EisensteinInt) = (OfNat.ofNat n : EisensteinInt) := by
  have : (OfNat.ofNat n : EisensteinInt) = (n : EisensteinInt) := rfl
  rw [this, conj_natCast]

lemma mul_conj_eq_normNat (x : EisensteinInt) : x * conj x = (normNat x : EisensteinInt) := by
  rw [mul_conj, ← normNat_coe_int]
  ext <;> simp

/-! ### 1. Basic properties of `cubicCharInt` and conjugation -/

lemma cubicCharInt_zero {p : EisensteinInt} (hp : IsGoodPrime p) :
    cubicCharInt p 0 = 0 := by
  rw [← map_zero (mkMod p), cubicCharInt_mk hp]; simp

lemma cubicCharInt_one {p : EisensteinInt} (hp : IsGoodPrime p) :
    cubicCharInt p 1 = 1 := by
  rw [← map_one (mkMod p), cubicCharInt_mk hp]
  have h1 : ¬ p ∣ (1 : EisensteinInt) := fun h => hp.2.1.not_unit (isUnit_of_dvd_one h)
  rw [dif_pos h1]
  have hch : (existsUnique_sextic_root hp h1).choose = 1 :=
    ((existsUnique_sextic_root hp h1).choose_spec.2 1 ⟨by simp [units6], by simp⟩).symm
  rw [hch, one_pow]

lemma cubicCharInt_neg_one {p : EisensteinInt} (hp : IsGoodPrime p) :
    cubicCharInt p (-1) = 1 := by
  rw [← map_one (mkMod p), ← map_neg, cubicCharInt_mk hp]
  have h1 : ¬ p ∣ (-1 : EisensteinInt) := fun h =>
    hp.2.1.not_unit (isUnit_of_dvd_unit h isUnit_one.neg)
  rw [dif_pos h1]
  set ζ := (existsUnique_sextic_root hp h1).choose
  have hmem : ζ ∈ units6 := (existsUnique_sextic_root hp h1).choose_spec.1.1
  have hmk : mkMod p ζ = (mkMod p (-1)) ^ ((normNat p - 1) / 6) :=
    (existsUnique_sextic_root hp h1).choose_spec.1.2
  have hsq : ζ ^ 2 ∈ units6 := by
    simp only [units6, mem_insert, mem_singleton] at hmem ⊢
    rcases hmem with h | h | h | h | h | h <;> rw [h] <;> decide
  have hmk_sq : mkMod p (ζ ^ 2) = mkMod p 1 := by
    rw [map_pow, hmk, ← pow_mul, map_neg, map_one]
    have h2 : Even ((normNat p - 1) / 6 * 2) := ⟨(normNat p - 1) / 6, by ring⟩
    exact h2.neg_one_pow
  exact mkMod_injOn_units6 hp hsq (by simp [units6]) hmk_sq

lemma cubicCharInt_mul {p : EisensteinInt} (hp : IsGoodPrime p) (x y : QuotMod p) :
    cubicCharInt p (x * y) = cubicCharInt p x * cubicCharInt p y := by
  apply toComplex_injective
  rw [map_mul, toComplex_cubicCharInt hp, toComplex_cubicCharInt hp, toComplex_cubicCharInt hp,
    chiPowMod_mul hp]

lemma cubicCharInt_cube {p : EisensteinInt} (hp : IsGoodPrime p) {x : QuotMod p} (hx : x ≠ 0) :
    (cubicCharInt p x) ^ 3 = 1 := by
  rcases cubicCharInt_mem_roots3 hp hx with h | h | h <;> rw [h] <;> decide

lemma sum_cubicCharInt_eq_zero {p : EisensteinInt} (hp : IsGoodPrime p) :
    letI : Fintype (QuotMod p) := @Fintype.ofFinite _ (finite_quotMod hp.ne_zero)
    ∑ x : QuotMod p, cubicCharInt p x = 0 := by
  letI : Fintype (QuotMod p) := @Fintype.ofFinite _ (finite_quotMod hp.ne_zero)
  apply toComplex_injective
  rw [map_sum, map_zero]
  simp_rw [toComplex_cubicCharInt hp]
  exact sum_chiPowMod_eq_zero hp (j := 2) (by norm_num)

lemma sum_cubicCharInt_sq_eq_zero {p : EisensteinInt} (hp : IsGoodPrime p) :
    letI : Fintype (QuotMod p) := @Fintype.ofFinite _ (finite_quotMod hp.ne_zero)
    ∑ x : QuotMod p, (cubicCharInt p x) ^ 2 = 0 := by
  letI : Fintype (QuotMod p) := @Fintype.ofFinite _ (finite_quotMod hp.ne_zero)
  apply toComplex_injective
  rw [map_sum, map_zero]
  have heq : ∀ x : QuotMod p, toComplex ((cubicCharInt p x) ^ 2) = chiPowMod p 4 x := by
    intro x
    rw [map_pow, toComplex_cubicCharInt hp, sq, ← chiPowMod_add_exp hp]
    norm_num
  simp_rw [heq]
  exact sum_chiPowMod_eq_zero hp (j := 4) (by norm_num)

lemma cubicSym_eq_toComplex_cubicCharInt {p : EisensteinInt} (hp : IsGoodPrime p)
    (u : EisensteinInt) :
    cubicSym p u = toComplex (cubicCharInt p (mkMod p u)) := by
  rw [cubicSym, chi_prime hp, toComplex_cubicCharInt hp, chiPowMod_mk hp]
  by_cases hu : p ∣ u
  · simp [sexticSym, dif_pos hp, hu]
  · simp [hu]

/-- Conjugation preserves `IsPrimary`. -/
lemma isPrimary_conj {n : EisensteinInt} (hn : IsPrimary n) : IsPrimary (conj n) := by
  rcases hn with ⟨k, hk⟩
  refine ⟨conj k, ?_⟩
  have h1 := congrArg conj hk
  rw [conj_sub, conj_one, conj_mul, conj_ofNat] at h1
  exact h1

/-- Conjugation preserves `Prime`. -/
lemma prime_conj {p : EisensteinInt} (hp : Prime p) : Prime (conj p) := by
  refine ⟨fun h => hp.1 (by simpa [conj_conj] using congrArg conj h),
    fun hu => hp.2.1 ?_, fun a b hab => ?_⟩
  · rcases hu with ⟨u, hu⟩
    refine isUnit_iff_exists_inv.mpr ⟨conj u.inv, ?_⟩
    have h1 := congrArg conj u.val_inv
    rw [conj_mul, hu, conj_conj, conj_one] at h1
    exact h1
  · rcases hab with ⟨c, hc⟩
    have h1 := congrArg conj hc
    rw [conj_mul, conj_mul, conj_conj] at h1
    rcases hp.2.2 (conj a) (conj b) ⟨conj c, h1⟩ with ⟨d, hd⟩ | ⟨d, hd⟩
    · left; refine ⟨conj d, ?_⟩
      have := congrArg conj hd; simpa [conj_mul, conj_conj] using this
    · right; refine ⟨conj d, ?_⟩
      have := congrArg conj hd; simpa [conj_mul, conj_conj] using this

/-- Conjugation preserves `IsGoodPrime`. -/
lemma isGoodPrime_conj {p : EisensteinInt} (hp : IsGoodPrime p) : IsGoodPrime (conj p) := by
  refine ⟨isPrimary_conj hp.1, prime_conj hp.2.1, ?_⟩
  intro h
  rcases h with ⟨k, hk⟩
  have h1 := congrArg conj hk
  rw [conj_conj, conj_mul, conj_ofNat] at h1
  exact hp.2.2 ⟨conj k, h1⟩

/-- Conjugation formula for `cubicCharInt`:
`cubicCharInt (conj p) (mkMod (conj p) (conj u)) = conj (cubicCharInt p (mkMod p u))`. -/
lemma cubicCharInt_conj {p : EisensteinInt} (hp : IsGoodPrime p) (u : EisensteinInt) :
    cubicCharInt (conj p) (mkMod (conj p) (conj u)) = conj (cubicCharInt p (mkMod p u)) := by
  have hp' := isGoodPrime_conj hp
  rw [cubicCharInt_mk hp', cubicCharInt_mk hp]
  have hdvd_iff : conj p ∣ conj u ↔ p ∣ u := by
    constructor
    · rintro ⟨k, hk⟩; refine ⟨conj k, ?_⟩
      have := congrArg conj hk; simpa [conj_mul, conj_conj] using this
    · rintro ⟨k, hk⟩; refine ⟨conj k, ?_⟩
      have := congrArg conj hk; simpa [conj_mul] using this
  by_cases hu : p ∣ u
  · simp [hu, hdvd_iff.mpr hu]
  · have hu' : ¬ conj p ∣ conj u := mt hdvd_iff.mp hu
    simp only [hu, hu', not_false_eq_true, ↓reduceDIte]
    set ζ := (existsUnique_sextic_root hp hu).choose
    have hζ_mem : ζ ∈ units6 := (existsUnique_sextic_root hp hu).choose_spec.1.1
    have hζ_mk : mkMod p ζ = (mkMod p u) ^ ((normNat p - 1) / 6) :=
      (existsUnique_sextic_root hp hu).choose_spec.1.2
    have hconj_mem : conj ζ ∈ units6 := by
      simp only [units6, mem_insert, mem_singleton] at hζ_mem ⊢
      rcases hζ_mem with h | h | h | h | h | h <;> rw [h] <;> decide
    have hconj_mk : mkMod (conj p) (conj ζ) =
        (mkMod (conj p) (conj u)) ^ ((normNat (conj p) - 1) / 6) := by
      rw [normNat_conj, ← map_pow (mkMod (conj p)), mkMod_eq_iff]
      rw [← map_pow (mkMod p), mkMod_eq_iff] at hζ_mk
      rcases hζ_mk with ⟨k, hk⟩
      refine ⟨conj k, ?_⟩
      have h1 := congrArg conj hk
      rw [conj_sub, conj_pow, conj_mul] at h1
      exact h1
    have hch : (existsUnique_sextic_root hp' hu').choose = conj ζ :=
      ((existsUnique_sextic_root hp' hu').choose_spec.2 (conj ζ) ⟨hconj_mem, hconj_mk⟩).symm
    rw [hch, conj_pow]

lemma cubicSym_conj {p : EisensteinInt} (hp : IsGoodPrime p) (u : EisensteinInt) :
    cubicSym (conj p) (conj u) = starRingEnd ℂ (cubicSym p u) := by
  have hp' := isGoodPrime_conj hp
  rw [cubicSym_eq_toComplex_cubicCharInt hp', cubicSym_eq_toComplex_cubicCharInt hp,
    cubicCharInt_conj hp, toComplex_conj]

/-! ### 2. Group-algebra Frobenius proof of Cubic Reciprocity -/

/-- The core Frobenius identity in `AddMonoidAlgebra (QuotMod q) (QuotMod p)`:
for any good primary prime `p` and any prime `q` with `3 ∣ (normNat q - 1)` and
`Nat.Coprime (normNat p) (normNat q)` (which holds for every good primary prime `q` of
coprime norm AND for `q = -2`), we have in `QuotMod q`:
`(mkMod q (p * normNat p)) ^ ((normNat q - 1) / 3) * mkMod q (cubicCharInt p (mkMod p (normNat q))) = 1`. -/
theorem frobenius_cubic_identity {p q : EisensteinInt} (hp : IsGoodPrime p)
    (hq_prime : Prime q) (hq_3 : 3 ∣ (normNat q - 1))
    (hcop : Nat.Coprime (normNat p) (normNat q)) :
    (mkMod q (p * (normNat p : EisensteinInt))) ^ ((normNat q - 1) / 3) *
      mkMod q (cubicCharInt p (mkMod p (normNat q : EisensteinInt))) = 1 := by
  letI : Fintype (QuotMod p) := @Fintype.ofFinite _ (finite_quotMod hp.ne_zero)
  letI : Fintype (QuotMod q) := @Fintype.ofFinite _ (finite_quotMod hq_prime.ne_zero)
  letI : Field (QuotMod p) := fieldQuotModOfPrime hp.2.1
  letI : Field (QuotMod q) := fieldQuotModOfPrime hq_prime
  -- Work in the commutative group algebra A = AddMonoidAlgebra (QuotMod q) (QuotMod p).
  let A := AddMonoidAlgebra (QuotMod q) (QuotMod p)
  let χ : QuotMod p → QuotMod q := fun x => mkMod q (cubicCharInt p x)
  have hχ_mul : ∀ x y, χ (x * y) = χ x * χ y := fun x y => by
    simp only [χ, cubicCharInt_mul hp, map_mul]
  have hχ_one : χ 1 = 1 := by simp only [χ, cubicCharInt_one hp, map_one]
  have hχ_neg_one : χ (-1) = 1 := by simp only [χ, cubicCharInt_neg_one hp, map_one]
  have hχ_zero : χ 0 = 0 := by simp only [χ, cubicCharInt_zero hp, map_zero]
  have hχ_cube : ∀ x : QuotMod p, x ≠ 0 → (χ x) ^ 3 = 1 := fun x hx => by
    simp only [χ, ← map_pow, cubicCharInt_cube hp hx, map_one]
  have hχ_sum : ∑ x : QuotMod p, χ x = 0 := by
    simp only [χ, ← map_sum, sum_cubicCharInt_eq_zero hp, map_zero]
  have hχ_sum_sq : ∑ x : QuotMod p, (χ x) ^ 2 = 0 := by
    simp only [χ, ← map_pow, ← map_sum, sum_cubicCharInt_sq_eq_zero hp, map_zero]
  -- Formal Gauss sum g = ∑_{x ∈ QuotMod p} χ(x) · [x] in A.
  let g : A := ∑ x : QuotMod p, AddMonoidAlgebra.single x (χ x)
  have hsingle_mul : ∀ (x y : QuotMod p) (a b : QuotMod q),
      (AddMonoidAlgebra.single x a : A) * AddMonoidAlgebra.single y b =
        AddMonoidAlgebra.single (x + y) (a * b) :=
    fun x y a b => AddMonoidAlgebra.single_mul_single x y a b
  have hsingle_sum : ∀ (z : QuotMod p) (s : Finset (QuotMod p)) (f : QuotMod p → QuotMod q),
      (∑ x ∈ s, (AddMonoidAlgebra.single z (f x) : A)) =
        AddMonoidAlgebra.single z (∑ x ∈ s, f x) := fun z s f =>
    (map_sum (AddMonoidAlgebra.singleAddHom (R := QuotMod q) (M := QuotMod p) z) f s).symm
  have hsingle_sub : ∀ (z : QuotMod p) (a b : QuotMod q),
      (AddMonoidAlgebra.single z (a - b) : A) =
        AddMonoidAlgebra.single z a - AddMonoidAlgebra.single z b := fun z a b =>
    map_sub (AddMonoidAlgebra.singleAddHom (R := QuotMod q) (M := QuotMod p) z) a b
  -- Step 1: Compute g^2 = mkMod q (-p) • ∑_z χ(z)^2 · [z].
  have hg_sq : g ^ 2 = ∑ z : QuotMod p,
      (AddMonoidAlgebra.single z (mkMod q (-p) * (χ z) ^ 2) : A) := by
    rw [sq]
    have hmul : g * g = ∑ z : QuotMod p,
        (AddMonoidAlgebra.single z (∑ x : QuotMod p, χ x * χ (z - x)) : A) := by
      dsimp only [g]
      rw [Finset.sum_mul]
      have hmul_step : ∑ x : QuotMod p, (AddMonoidAlgebra.single x (χ x) : A) *
            ∑ y : QuotMod p, AddMonoidAlgebra.single y (χ y) =
          ∑ x : QuotMod p, ∑ y : QuotMod p, (AddMonoidAlgebra.single (x + y) (χ x * χ y) : A) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => hsingle_mul x y (χ x) (χ y)
      rw [hmul_step]
      calc ∑ x : QuotMod p, ∑ y : QuotMod p, (AddMonoidAlgebra.single (x + y) (χ x * χ y) : A)
          = ∑ x : QuotMod p, ∑ z : QuotMod p, (AddMonoidAlgebra.single z (χ x * χ (z - x)) : A) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            exact Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => by
              change AddMonoidAlgebra.single (x + y) (χ x * χ y) =
                AddMonoidAlgebra.single (x + y) (χ x * χ (x + y - x))
              rw [add_sub_cancel_left]
        _ = ∑ z : QuotMod p, ∑ x : QuotMod p, (AddMonoidAlgebra.single z (χ x * χ (z - x)) : A) :=
            Finset.sum_comm
        _ = ∑ z : QuotMod p, (AddMonoidAlgebra.single z (∑ x : QuotMod p, χ x * χ (z - x)) : A) := by
            refine Finset.sum_congr rfl fun z _ => hsingle_sum z _ _
    rw [hmul]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    by_cases hz : z = 0
    · subst hz
      simp only [hχ_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_sub]
      calc ∑ x : QuotMod p, χ x * χ (-x)
          = ∑ x : QuotMod p, (χ x) ^ 2 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [show -x = (-1 : QuotMod p) * x by ring, hχ_mul, hχ_neg_one, one_mul, sq]
        _ = 0 := hχ_sum_sq
    · have hJ : ∑ t : QuotMod p, χ t * χ (1 - t) = mkMod q (-p) := by
        have hJ_int : ∑ t : QuotMod p, cubicCharInt p t * cubicCharInt p (1 - t) = -p := by
          apply toComplex_injective
          rw [map_sum, map_neg]
          have h1 : ∀ t : QuotMod p, toComplex (cubicCharInt p t * cubicCharInt p (1 - t)) =
              chiPowMod p 2 t * chiPowMod p 2 (1 - t) := fun t => by
            rw [map_mul, toComplex_cubicCharInt hp, toComplex_cubicCharInt hp]
          simp_rw [h1]
          have hJ_eval := jacobi_cubic_eq_neg_prime hp
          simpa only [jacobiSum, dif_pos hp] using hJ_eval
        rw [← hJ_int, map_sum]
        refine Finset.sum_congr rfl fun t _ => map_mul (mkMod q) _ _
      calc ∑ x : QuotMod p, χ x * χ (z - x)
          = ∑ t : QuotMod p, χ (z * t) * χ (z - z * t) :=
            (Fintype.sum_equiv (Equiv.mulLeft₀ z hz) _ _ fun _ => rfl).symm
        _ = ∑ t : QuotMod p, (χ z) ^ 2 * (χ t * χ (1 - t)) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [show z - z * t = z * (1 - t) by ring, hχ_mul, hχ_mul]; ring
        _ = (χ z) ^ 2 * ∑ t : QuotMod p, χ t * χ (1 - t) := (Finset.mul_sum _ _ _).symm
        _ = mkMod q (-p) * (χ z) ^ 2 := by rw [hJ, mul_comm]
  -- Step 2: Compute g^3 = mkMod q (-p) * (N(p) · [0] - ∑_u [u]), hence g^4 = mkMod q (-p * N(p)) • g.
  have hg_cube : g ^ 3 = ∑ u : QuotMod p,
      (AddMonoidAlgebra.single u (mkMod q (-p) * ((if u = 0 then (normNat p : QuotMod q) else 0) - 1)) : A) := by
    rw [pow_succ, hg_sq]
    have hmul : (∑ z : QuotMod p, (AddMonoidAlgebra.single z (mkMod q (-p) * (χ z) ^ 2) : A)) * g =
        ∑ u : QuotMod p, (AddMonoidAlgebra.single u
          (mkMod q (-p) * ∑ z : QuotMod p, (χ z) ^ 2 * χ (u - z)) : A) := by
      dsimp only [g]
      rw [Finset.sum_mul]
      have hmul_step : ∑ z : QuotMod p, (AddMonoidAlgebra.single z (mkMod q (-p) * (χ z) ^ 2) : A) *
            ∑ w : QuotMod p, AddMonoidAlgebra.single w (χ w) =
          ∑ z : QuotMod p, ∑ w : QuotMod p,
            (AddMonoidAlgebra.single (z + w) (mkMod q (-p) * (χ z) ^ 2 * χ w) : A) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => hsingle_mul z w _ _
      rw [hmul_step]
      calc ∑ z : QuotMod p, ∑ w : QuotMod p,
              (AddMonoidAlgebra.single (z + w) (mkMod q (-p) * (χ z) ^ 2 * χ w) : A)
          = ∑ z : QuotMod p, ∑ u : QuotMod p,
              (AddMonoidAlgebra.single u (mkMod q (-p) * ((χ z) ^ 2 * χ (u - z))) : A) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            exact Fintype.sum_equiv (Equiv.addLeft z) _ _ fun w => by
              change AddMonoidAlgebra.single (z + w) (mkMod q (-p) * (χ z) ^ 2 * χ w) =
                AddMonoidAlgebra.single (z + w) (mkMod q (-p) * ((χ z) ^ 2 * χ (z + w - z)))
              rw [add_sub_cancel_left, mul_assoc]
        _ = ∑ u : QuotMod p, ∑ z : QuotMod p,
              (AddMonoidAlgebra.single u (mkMod q (-p) * ((χ z) ^ 2 * χ (u - z))) : A) :=
            Finset.sum_comm
        _ = ∑ u : QuotMod p, (AddMonoidAlgebra.single u
              (mkMod q (-p) * ∑ z : QuotMod p, (χ z) ^ 2 * χ (u - z)) : A) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [hsingle_sum u]
            congr 1
            exact (Finset.mul_sum _ _ _).symm
    rw [hmul]
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 2
    by_cases hu : u = 0
    · subst hu
      rw [if_pos rfl]
      have hcard : Fintype.card (QuotMod p) = normNat p := by
        rw [← Nat.card_eq_fintype_card, natCard_quotMod_eq_normNat hp.ne_zero]
      calc ∑ z : QuotMod p, (χ z) ^ 2 * χ (0 - z)
          = ∑ z ∈ Finset.univ.erase (0 : QuotMod p), (1 : QuotMod q) := by
            rw [← Finset.add_sum_erase _ _ (mem_univ (0 : QuotMod p)),
              hχ_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_add]
            refine Finset.sum_congr rfl fun z hz => ?_
            have hz0 : z ≠ 0 := (mem_erase.mp hz).1
            rw [zero_sub, show -z = (-1 : QuotMod p) * z by ring, hχ_mul, hχ_neg_one, one_mul,
              ← pow_succ, hχ_cube z hz0]
        _ = ((Finset.univ.erase (0 : QuotMod p)).card : QuotMod q) := by simp
        _ = (normNat p : QuotMod q) - 1 := by
            rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, hcard,
              Nat.cast_sub (normNat_pos hp.ne_zero), Nat.cast_one]
    · rw [if_neg hu, zero_sub]
      have hsum_t : ∑ t : QuotMod p, (χ t) ^ 2 * χ (1 - t) = -1 := by
        rw [← Finset.add_sum_erase _ _ (mem_univ (0 : QuotMod p)),
          hχ_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul, zero_add]
        have hstep : ∀ t ∈ Finset.univ.erase (0 : QuotMod p),
            (χ t) ^ 2 * χ (1 - t) = χ (t⁻¹ - 1) := by
          intro t ht
          have ht0 : t ≠ 0 := (mem_erase.mp ht).1
          have hinv : χ t * χ t⁻¹ = 1 := by rw [← hχ_mul, mul_inv_cancel₀ ht0, hχ_one]
          have hsq_inv : (χ t) ^ 2 = χ t⁻¹ := by
            have h3 := hχ_cube t ht0
            have hne : χ t ≠ 0 := fun h => by rw [h, zero_pow (by norm_num)] at h3; exact zero_ne_one h3
            exact mul_left_cancel₀ hne (by rw [← pow_succ', h3, hinv])
          rw [hsq_inv, ← hχ_mul, mul_sub, mul_one, inv_mul_cancel₀ ht0]
        rw [Finset.sum_congr rfl hstep]
        have hbij : ∑ t ∈ Finset.univ.erase (0 : QuotMod p), χ (t⁻¹ - 1) =
            ∑ s ∈ Finset.univ.erase (-1 : QuotMod p), χ s := by
          refine Finset.sum_bij (fun t _ => t⁻¹ - 1) ?_ ?_ ?_ ?_
          · intro t ht
            have ht0 : t ≠ 0 := (mem_erase.mp ht).1
            exact mem_erase.mpr ⟨fun h => inv_ne_zero ht0 (by linear_combination h), mem_univ _⟩
          · intro t₁ _ t₂ _ h
            exact inv_injective (by linear_combination h)
          · intro s hs
            have hs1 : s + 1 ≠ 0 := fun h => (mem_erase.mp hs).1 (by linear_combination h)
            refine ⟨(s + 1)⁻¹, mem_erase.mpr ⟨inv_ne_zero hs1, mem_univ _⟩, by rw [inv_inv]; ring⟩
          · intro _ _; rfl
        rw [hbij]
        have htotal := hχ_sum
        rw [← Finset.add_sum_erase _ _ (mem_univ (-1 : QuotMod p)), hχ_neg_one] at htotal
        linear_combination htotal
      calc ∑ z : QuotMod p, (χ z) ^ 2 * χ (u - z)
          = ∑ t : QuotMod p, (χ (u * t)) ^ 2 * χ (u - u * t) :=
            (Fintype.sum_equiv (Equiv.mulLeft₀ u hu) _ _ fun _ => rfl).symm
        _ = ∑ t : QuotMod p, (χ u) ^ 3 * ((χ t) ^ 2 * χ (1 - t)) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [show u - u * t = u * (1 - t) by ring, hχ_mul, hχ_mul]; ring
        _ = ∑ t : QuotMod p, (χ t) ^ 2 * χ (1 - t) := by
            refine Finset.sum_congr rfl fun t _ => by rw [hχ_cube u hu, one_mul]
        _ = -1 := hsum_t
  -- From g^3, multiply by g: the constant ∑_u [u] annihilates g!
  have hg_four : g ^ 4 = mkMod q (-p * (normNat p : EisensteinInt)) • g := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, hg_cube]
    have hsplit : (∑ u : QuotMod p, (AddMonoidAlgebra.single u
          (mkMod q (-p) * ((if u = 0 then (normNat p : QuotMod q) else 0) - 1)) : A)) =
        (AddMonoidAlgebra.single 0 (mkMod q (-p) * (normNat p : QuotMod q)) : A) -
          ∑ u : QuotMod p, (AddMonoidAlgebra.single u (mkMod q (-p)) : A) := by
      have h1 : ∀ u : QuotMod p,
          (AddMonoidAlgebra.single u
            (mkMod q (-p) * ((if u = 0 then (normNat p : QuotMod q) else 0) - 1)) : A) =
          (AddMonoidAlgebra.single u (if u = 0 then mkMod q (-p) * (normNat p : QuotMod q) else 0) : A) -
          (AddMonoidAlgebra.single u (mkMod q (-p)) : A) := fun u => by
        rw [← hsingle_sub u]
        congr 1; split_ifs <;> ring
      simp_rw [h1, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single (0 : QuotMod p)]
      · simp
      · intro u _ hu; simp [hu]
      · intro h; exact absurd (mem_univ _) h
    rw [hsplit, sub_mul]
    have hann : (∑ u : QuotMod p, (AddMonoidAlgebra.single u (mkMod q (-p)) : A)) * g = 0 := by
      dsimp only [g]
      rw [Finset.sum_mul]
      have hmul_step : ∑ u : QuotMod p, (AddMonoidAlgebra.single u (mkMod q (-p)) : A) *
            ∑ x : QuotMod p, AddMonoidAlgebra.single x (χ x) =
          ∑ u : QuotMod p, ∑ x : QuotMod p,
            (AddMonoidAlgebra.single (u + x) (mkMod q (-p) * χ x) : A) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => hsingle_mul u x _ _
      rw [hmul_step]
      calc ∑ u : QuotMod p, ∑ x : QuotMod p,
              (AddMonoidAlgebra.single (u + x) (mkMod q (-p) * χ x) : A)
          = ∑ x : QuotMod p, ∑ u : QuotMod p,
              (AddMonoidAlgebra.single (u + x) (mkMod q (-p) * χ x) : A) := Finset.sum_comm
        _ = ∑ x : QuotMod p, ∑ v : QuotMod p,
              (AddMonoidAlgebra.single v (mkMod q (-p) * χ x) : A) := by
            refine Finset.sum_congr rfl fun x _ =>
              Fintype.sum_equiv (Equiv.addRight x) _ _ fun _ => rfl
        _ = ∑ v : QuotMod p, ∑ x : QuotMod p,
              (AddMonoidAlgebra.single v (mkMod q (-p) * χ x) : A) := Finset.sum_comm
        _ = ∑ v : QuotMod p, (AddMonoidAlgebra.single v (mkMod q (-p) * ∑ x : QuotMod p, χ x) : A) := by
            refine Finset.sum_congr rfl fun v _ => by
              rw [hsingle_sum v, ← Finset.mul_sum]
        _ = 0 := by simp [hχ_sum]
    rw [hann, sub_zero]
    dsimp only [g]
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hsingle_mul, zero_add, AddMonoidAlgebra.smul_single, smul_eq_mul, map_mul, map_natCast]
  -- By induction on k, g^(3k + 1) = (mkMod q (-p * N(p)))^k • g.
  have hg_pow : ∀ k : ℕ, g ^ (3 * k + 1) =
      (mkMod q (-p * (normNat p : EisensteinInt))) ^ k • g := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 3 * (k + 1) + 1 = (3 * k + 1) + 3 by ring, pow_add, ih, smul_mul_assoc,
        ← pow_succ', show (3 : ℕ) + 1 = 4 by rfl, hg_four, smul_smul, pow_succ]
  -- Step 3: Compute g^(N(q)) via Frobenius on A (which has characteristic r, with N(q) = r^n).
  set r : ℕ := ringChar (QuotMod q)
  have hchar_q : CharP (QuotMod q) r := ringChar.charP (QuotMod q)
  obtain ⟨n, hr_prime, hcard_q⟩ := FiniteField.card (QuotMod q) r
  haveI : Fact r.Prime := ⟨hr_prime⟩
  have hcard_eq : Fintype.card (QuotMod q) = normNat q := by
    rw [← Nat.card_eq_fintype_card, natCard_quotMod_eq_normNat hq_prime.ne_zero]
  have hNq_eq : normNat q = r ^ (n : ℕ) := by rw [← hcard_eq, hcard_q]
  have hchar_A : CharP A r := by
    have hinj : Function.Injective (algebraMap (QuotMod q) A) :=
      RingHom.injective (algebraMap (QuotMod q) A)
    exact charP_of_injective_algebraMap hinj r
  have hsum_pow : ∀ (s : Finset (QuotMod p)) (f : QuotMod p → A),
      (∑ x ∈ s, f x) ^ (r ^ (n : ℕ)) = ∑ x ∈ s, (f x) ^ (r ^ (n : ℕ)) := by
    intro s f
    induction s using Finset.induction_on with
    | empty =>
      simp [zero_pow (pow_ne_zero _ hr_prime.ne_zero)]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char_pow, ih]
  have hNq_pos : 0 < normNat q := normNat_pos hq_prime.ne_zero
  have hNq_ne1 : normNat q ≠ 1 := fun h => hq_prime.not_unit (isUnit_iff_normNat_eq_one.mpr h)
  have hNq_mod : normNat q = 3 * ((normNat q - 1) / 3) + 1 := by omega
  have hg_lhs : g ^ (normNat q) =
      (mkMod q (-p * (normNat p : EisensteinInt))) ^ ((normNat q - 1) / 3) • g := by
    conv_lhs => rw [hNq_mod]
    exact hg_pow ((normNat q - 1) / 3)
  have hNq_unit : (normNat q : QuotMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ (normNat q : EisensteinInt) := by
      rwa [← mkMod_eq_zero_iff, map_natCast]
    have hndvd : normNat p ∣ normNat (normNat q : EisensteinInt) := normNat_dvd_of_dvd hdvd
    rw [normNat_natCast] at hndvd
    have hcop2 : Nat.Coprime (normNat p) ((normNat q) ^ 2) := hcop.pow_right 2
    have hp1 : normNat p = 1 :=
      Nat.eq_one_of_dvd_one (hcop2 ▸ Nat.dvd_gcd (dvd_refl (normNat p)) hndvd)
    exact hp.2.1.not_unit (isUnit_iff_normNat_eq_one.mpr hp1)
  have hχ_Nq_ne : χ (normNat q : QuotMod p) ≠ 0 := by
    intro h0
    have h3 := hχ_cube (normNat q : QuotMod p) hNq_unit
    rw [h0, zero_pow (by norm_num)] at h3
    exact zero_ne_one h3
  have hg_rhs : g ^ (normNat q) = (χ (normNat q : QuotMod p))⁻¹ • g := by
    conv_lhs => rw [hNq_eq]
    dsimp only [g]
    rw [hsum_pow]
    have hterm : ∀ x : QuotMod p,
        (AddMonoidAlgebra.single x (χ x) : A) ^ (r ^ (n : ℕ)) =
          AddMonoidAlgebra.single ((normNat q : QuotMod p) * x) (χ x) := by
      intro x
      rw [AddMonoidAlgebra.single_pow, ← hNq_eq, nsmul_eq_mul, ← hcard_eq,
        FiniteField.pow_card (χ x)]
    simp_rw [hterm]
    rw [Finset.smul_sum]
    have hrew : ∑ x : QuotMod p, (AddMonoidAlgebra.single ((normNat q : QuotMod p) * x) (χ x) : A) =
        ∑ y : QuotMod p, (AddMonoidAlgebra.single y (χ ((normNat q : QuotMod p)⁻¹ * y)) : A) := by
      refine Fintype.sum_equiv (Equiv.mulLeft₀ (normNat q : QuotMod p) hNq_unit) _ _ fun x => ?_
      simp [inv_mul_cancel_left₀ hNq_unit]
    rw [hrew]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, hχ_mul]
    congr 1
    have hinv : χ (normNat q : QuotMod p) * χ ((normNat q : QuotMod p)⁻¹) = 1 := by
      rw [← hχ_mul, mul_inv_cancel₀ hNq_unit, hχ_one]
    have heq_inv : χ ((normNat q : QuotMod p)⁻¹) = (χ (normNat q : QuotMod p))⁻¹ :=
      mul_left_cancel₀ hχ_Nq_ne (by rw [mul_inv_cancel₀ hχ_Nq_ne, hinv])
    rw [heq_inv]
  -- Compare coefficients at (1 : QuotMod p) using AddMonoidAlgebra.coeff!
  have hg1 : g.coeff (1 : QuotMod p) = 1 := by
    dsimp only [g]
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single (1 : QuotMod p)]
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, hχ_one]
    · intro x _ hx; rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hx.symm]
    · intro h; exact absurd (mem_univ _) h
  have heq_smul : (mkMod q (-p * (normNat p : EisensteinInt))) ^ ((normNat q - 1) / 3) • g =
      (χ (normNat q : QuotMod p))⁻¹ • g := hg_lhs.symm.trans hg_rhs
  have heq_1 : (mkMod q (-p * (normNat p : EisensteinInt))) ^ ((normNat q - 1) / 3) =
      (χ (normNat q : QuotMod p))⁻¹ := by
    have h1 := congrArg (fun f : A => f.coeff (1 : QuotMod p)) heq_smul
    rw [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, hg1, mul_one, mul_one] at h1
    exact h1
  have hneg1_pow : (-1 : QuotMod q) ^ ((normNat q - 1) / 3) = 1 := by
    by_cases h2 : (2 : QuotMod q) = 0
    · have h1 : (-1 : QuotMod q) = 1 := by linear_combination -h2
      rw [h1, one_pow]
    · have hr_ne2 : r ≠ 2 := by
        intro hr2
        have hzero : (2 : QuotMod q) = 0 := by
          have := CharP.cast_eq_zero (QuotMod q) r
          rwa [hr2, Nat.cast_ofNat] at this
        exact h2 hzero
      have hr_odd : Odd r := hr_prime.odd_of_ne_two hr_ne2
      have hNq_odd : Odd (normNat q) := by rw [hNq_eq]; exact hr_odd.pow
      rcases hNq_odd with ⟨t, ht⟩
      have heven : Even ((normNat q - 1) / 3) := ⟨t / 3, by omega⟩
      exact heven.neg_one_pow
  have hprod : (mkMod q (p * (normNat p : EisensteinInt))) ^ ((normNat q - 1) / 3) *
      χ (normNat q : QuotMod p) = 1 := by
    have hneg : (mkMod q (-p * (normNat p : EisensteinInt))) ^ ((normNat q - 1) / 3) =
        (mkMod q (p * (normNat p : EisensteinInt))) ^ ((normNat q - 1) / 3) := by
      rw [show (-p * (normNat p : EisensteinInt)) = (-1) * (p * (normNat p : EisensteinInt)) by ring,
        map_mul, map_neg, map_one, mul_pow, hneg1_pow, one_mul]
    rw [← hneg, heq_1, inv_mul_cancel₀ hχ_Nq_ne]
  simpa only [χ, map_natCast] using hprod

/-! ### 3. Eisenstein Cubic Reciprocity and Supplementary Law for `2` -/

/-- The cube roots of unity `{1, ω, ω²}` are distinct in `QuotMod (-2)`. -/
lemma mkMod_neg_two_inj_roots3 {u v : EisensteinInt}
    (hu : u = 1 ∨ u = omega ∨ u = omega ^ 2)
    (hv : v = 1 ∨ v = omega ∨ v = omega ^ 2)
    (heq : mkMod (-2) u = mkMod (-2) v) : u = v := by
  rw [mkMod_eq_iff] at heq
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  all_goals first
    | rfl
    | (exfalso; rcases heq with ⟨k, hk⟩
       have ha := congrArg a hk
       have hb := congrArg b hk
       simp [omega, sq] at ha hb
       omega)

/-- `-2` is a primary prime in `EisensteinInt` with `normNat (-2) = 4`. -/
lemma prime_neg_two : Prime (-2 : EisensteinInt) := by
  have hnorm : normNat (-2 : EisensteinInt) = 4 := by decide
  rw [← irreducible_iff_prime]
  refine ⟨fun hu => by
      have := isUnit_iff_normNat_eq_one.mp hu; omega, fun a b hab => ?_⟩
  have hmul : normNat a * normNat b = 4 := by rw [← normNat_mul, ← hab, hnorm]
  have ha_ne2 : normNat a ≠ 2 := by
    intro h2
    have hmod : (normZ a) % 3 ≠ 2 := by
      have h1 : (a.a % 3) = 0 ∨ (a.a % 3) = 1 ∨ (a.a % 3) = 2 := by omega
      have h2' : (a.b % 3) = 0 ∨ (a.b % 3) = 1 ∨ (a.b % 3) = 2 := by omega
      have hmod_eq : (a.a ^ 2 - a.a * a.b + a.b ^ 2) % 3 =
          ((a.a % 3) ^ 2 - (a.a % 3) * (a.b % 3) + (a.b % 3) ^ 2) % 3 := by
        have ha3 : 3 * (a.a / 3) + a.a % 3 = a.a := Int.mul_ediv_add_emod a.a 3
        have hb3 : 3 * (a.b / 3) + a.b % 3 = a.b := Int.mul_ediv_add_emod a.b 3
        set qa := a.a / 3; set ra := a.a % 3
        set qb := a.b / 3; set rb := a.b % 3
        have hdiff : (a.a ^ 2 - a.a * a.b + a.b ^ 2) - (ra ^ 2 - ra * rb + rb ^ 2) =
            3 * (3 * qa ^ 2 + 2 * qa * ra - 3 * qa * qb - qa * rb - ra * qb + 3 * qb ^ 2 + 2 * qb * rb) := by
          rw [← ha3, ← hb3]; ring
        omega
      change (a.a ^ 2 - a.a * a.b + a.b ^ 2) % 3 ≠ 2
      rw [hmod_eq]
      rcases h1 with h1 | h1 | h1 <;> rcases h2' with h2' | h2' | h2' <;>
        rw [h1, h2'] <;> norm_num
    have hz : (normNat a : ℤ) = normZ a := normNat_coe_int a
    omega
  have ha1_or_b1 : normNat a = 1 ∨ normNat b = 1 := by
    have ha_pos : 0 < normNat a := by
      by_contra h; push Not at h; have h0 : normNat a = 0 := by omega
      rw [h0, zero_mul] at hmul; omega
    have : normNat a ∣ 4 := ⟨normNat b, hmul.symm⟩
    have ha_le : normNat a ≤ 4 := Nat.le_of_dvd (by norm_num) this
    interval_cases h : normNat a
    · left; rfl
    · omega
    · omega
    · right; omega
  rcases ha1_or_b1 with h | h
  · left; exact isUnit_iff_normNat_eq_one.mpr h
  · right; exact isUnit_iff_normNat_eq_one.mpr h

/-- **Supplementary law for `2`**: for every good primary prime `p`,
`mkMod (-2) (cubicCharInt p (mkMod p 2)) = mkMod (-2) p`.
In particular, `sexticSym 4 p = cubicSym p 2` depends only on `p mod 2𝒪`. -/
theorem cubicCharInt_two_mod_two {p : EisensteinInt} (hp : IsGoodPrime p) :
    mkMod (-2) (cubicCharInt p (mkMod p 2)) = mkMod (-2) p := by
  have hnorm2 : normNat (-2 : EisensteinInt) = 4 := by decide
  have hcop : Nat.Coprime (normNat p) (normNat (-2 : EisensteinInt)) := by
    rw [hnorm2]
    have h2 : ¬ (2 : EisensteinInt) ∣ p := hp.2.2
    have hodd : ¬ 2 ∣ normNat p := by
      intro hd
      have h2p : (2 : EisensteinInt) ∣ p * conj p := by
        rw [mul_conj_eq_normNat]
        rcases hd with ⟨k, hk⟩
        exact ⟨(k : EisensteinInt), by rw [hk, Nat.cast_mul]; rfl⟩
      have hprime2 : Prime (2 : EisensteinInt) := by
        have hassoc : Associated (-2 : EisensteinInt) 2 := ⟨-1, by simp⟩
        exact hassoc.prime_iff.mp prime_neg_two
      rcases hprime2.dvd_or_dvd h2p with h | h
      · exact h2 h
      · rcases h with ⟨k, hk⟩
        have h1 := congrArg conj hk
        rw [conj_conj, conj_mul, conj_ofNat] at h1
        exact h2 ⟨conj k, h1⟩
    have hcop2 : Nat.Coprime (normNat p) 2 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd).symm
    exact hcop2.pow_right 2
  have hfrob := frobenius_cubic_identity hp prime_neg_two (by rw [hnorm2]) hcop
  rw [hnorm2] at hfrob
  simp only [Nat.reduceSub, Nat.div_self (by norm_num : 0 < 3), pow_one] at hfrob
  have hodd_mod : mkMod (-2) (normNat p : EisensteinInt) = 1 := by
    have hodd : normNat p % 2 = 1 := by
      have h2 := Nat.Coprime.coprime_dvd_right (by norm_num : 2 ∣ 4) (hnorm2 ▸ hcop)
      have hnd := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp h2.symm
      omega
    rw [← map_one (mkMod (-2)), mkMod_eq_iff]
    refine ⟨-(((normNat p - 1) / 2 : ℕ) : EisensteinInt), ?_⟩
    ext
    · simp only [sub_a, natCast_a, one_a, mul_a, neg_a, two_a, two_b, neg_b, natCast_b]
      omega
    · simp
  rw [map_mul, hodd_mod, mul_one] at hfrob
  have h4_cast : ((4 : ℕ) : EisensteinInt) = 2 * 2 := by decide
  have hsq : cubicCharInt p (mkMod p ((4 : ℕ) : EisensteinInt)) =
      (cubicCharInt p (mkMod p 2)) ^ 2 := by
    rw [h4_cast, map_mul, cubicCharInt_mul hp, sq]
  rw [hsq, map_pow] at hfrob
  have h2_ne : mkMod p 2 ≠ 0 := mt mkMod_eq_zero_iff.mp hp.not_dvd_two
  have hcube : (mkMod (-2) (cubicCharInt p (mkMod p 2))) ^ 3 = 1 := by
    rw [← map_pow, cubicCharInt_cube hp h2_ne, map_one]
  calc mkMod (-2) (cubicCharInt p (mkMod p 2))
      = (mkMod (-2) p * (mkMod (-2) (cubicCharInt p (mkMod p 2))) ^ 2) *
          mkMod (-2) (cubicCharInt p (mkMod p 2)) := by rw [hfrob, one_mul]
    _ = mkMod (-2) p * (mkMod (-2) (cubicCharInt p (mkMod p 2))) ^ 3 := by ring
    _ = mkMod (-2) p := by rw [hcube, mul_one]

/-- **Cubic reciprocity for good primary primes of coprime norm**:
`cubicSym p q = cubicSym q p` whenever `Nat.Coprime (normNat p) (normNat q)`. -/
theorem cubicSym_symm_of_coprime_norm {p q : EisensteinInt} (hp : IsGoodPrime p)
    (hq : IsGoodPrime q) (hcop : Nat.Coprime (normNat p) (normNat q)) :
    cubicSym p q = cubicSym q p := by
  have h3q : 3 ∣ (normNat q - 1) := dvd_trans (by norm_num : 3 ∣ 6) (six_dvd_normNat_sub_one hq)
  have h3p : 3 ∣ (normNat p - 1) := dvd_trans (by norm_num : 3 ∣ 6) (six_dvd_normNat_sub_one hp)
  have hf1 := frobenius_cubic_identity hp hq.2.1 h3q hcop
  have hf2 := frobenius_cubic_identity hq hp.2.1 h3p hcop.symm
  rw [← mkMod_cubicCharInt hq, ← map_mul] at hf1
  rw [← mkMod_cubicCharInt hp, ← map_mul] at hf2
  have hrel1 : cubicSym q p * cubicSym q (normNat p : EisensteinInt) *
      cubicSym p (normNat q : EisensteinInt) = 1 := by
    have hprod_mem : cubicCharInt q (mkMod q (p * (normNat p : EisensteinInt))) *
        cubicCharInt p (mkMod p (normNat q : EisensteinInt)) ∈ units6 := by
      have hpq_ne : mkMod q (p * (normNat p : EisensteinInt)) ≠ 0 := by
        intro h0
        have hndvd := normNat_dvd_of_dvd (mkMod_eq_zero_iff.mp h0)
        rw [normNat_mul, normNat_natCast] at hndvd
        have hcop3 : Nat.Coprime (normNat q) (normNat p * (normNat p) ^ 2) :=
          hcop.symm.mul_right (hcop.symm.pow_right 2)
        have hq1 : normNat q = 1 :=
          Nat.eq_one_of_dvd_one (hcop3 ▸ Nat.dvd_gcd (dvd_refl (normNat q)) hndvd)
        exact hq.2.1.not_unit (isUnit_iff_normNat_eq_one.mpr hq1)
      have hqp_ne : mkMod p (normNat q : EisensteinInt) ≠ 0 := by
        intro h0
        have hndvd := normNat_dvd_of_dvd (mkMod_eq_zero_iff.mp h0)
        rw [normNat_natCast] at hndvd
        have hcop2 : Nat.Coprime (normNat p) ((normNat q) ^ 2) := hcop.pow_right 2
        have hp1 : normNat p = 1 :=
          Nat.eq_one_of_dvd_one (hcop2 ▸ Nat.dvd_gcd (dvd_refl (normNat p)) hndvd)
        exact hp.2.1.not_unit (isUnit_iff_normNat_eq_one.mpr hp1)
      rcases cubicCharInt_mem_roots3 hq hpq_ne with h1 | h1 | h1 <;>
        rcases cubicCharInt_mem_roots3 hp hqp_ne with h2 | h2 | h2 <;>
        rw [h1, h2] <;> decide
    have heq1 : cubicCharInt q (mkMod q (p * (normNat p : EisensteinInt))) *
        cubicCharInt p (mkMod p (normNat q : EisensteinInt)) = 1 :=
      mkMod_injOn_units6 hq hprod_mem (by simp [units6]) (hf1.trans (map_one _).symm)
    have hC := congrArg toComplex heq1
    rw [map_mul, map_one, map_mul (mkMod q), cubicCharInt_mul hq, map_mul,
      ← cubicSym_eq_toComplex_cubicCharInt hq, ← cubicSym_eq_toComplex_cubicCharInt hq,
      ← cubicSym_eq_toComplex_cubicCharInt hp] at hC
    exact hC
  have hrel2 : cubicSym p q * cubicSym p (normNat q : EisensteinInt) *
      cubicSym q (normNat p : EisensteinInt) = 1 := by
    have hprod_mem : cubicCharInt p (mkMod p (q * (normNat q : EisensteinInt))) *
        cubicCharInt q (mkMod q (normNat p : EisensteinInt)) ∈ units6 := by
      have hqp_ne : mkMod p (q * (normNat q : EisensteinInt)) ≠ 0 := by
        intro h0
        have hndvd := normNat_dvd_of_dvd (mkMod_eq_zero_iff.mp h0)
        rw [normNat_mul, normNat_natCast] at hndvd
        have hcop3 : Nat.Coprime (normNat p) (normNat q * (normNat q) ^ 2) :=
          hcop.mul_right (hcop.pow_right 2)
        have hp1 : normNat p = 1 :=
          Nat.eq_one_of_dvd_one (hcop3 ▸ Nat.dvd_gcd (dvd_refl (normNat p)) hndvd)
        exact hp.2.1.not_unit (isUnit_iff_normNat_eq_one.mpr hp1)
      have hpq_ne : mkMod q (normNat p : EisensteinInt) ≠ 0 := by
        intro h0
        have hndvd := normNat_dvd_of_dvd (mkMod_eq_zero_iff.mp h0)
        rw [normNat_natCast] at hndvd
        have hcop2 : Nat.Coprime (normNat q) ((normNat p) ^ 2) := hcop.symm.pow_right 2
        have hq1 : normNat q = 1 :=
          Nat.eq_one_of_dvd_one (hcop2 ▸ Nat.dvd_gcd (dvd_refl (normNat q)) hndvd)
        exact hq.2.1.not_unit (isUnit_iff_normNat_eq_one.mpr hq1)
      rcases cubicCharInt_mem_roots3 hp hqp_ne with h1 | h1 | h1 <;>
        rcases cubicCharInt_mem_roots3 hq hpq_ne with h2 | h2 | h2 <;>
        rw [h1, h2] <;> decide
    have heq2 : cubicCharInt p (mkMod p (q * (normNat q : EisensteinInt))) *
        cubicCharInt q (mkMod q (normNat p : EisensteinInt)) = 1 :=
      mkMod_injOn_units6 hp hprod_mem (by simp [units6]) (hf2.trans (map_one _).symm)
    have hC := congrArg toComplex heq2
    rw [map_mul, map_one, map_mul (mkMod p), cubicCharInt_mul hp, map_mul,
      ← cubicSym_eq_toComplex_cubicCharInt hp, ← cubicSym_eq_toComplex_cubicCharInt hp,
      ← cubicSym_eq_toComplex_cubicCharInt hq] at hC
    exact hC
  set C := cubicSym q (normNat p : EisensteinInt) * cubicSym p (normNat q : EisensteinInt)
  have h1 : cubicSym q p * C = 1 := by simpa [C, mul_assoc] using hrel1
  have h2 : cubicSym p q * C = 1 := by
    have : cubicSym p q * C = cubicSym p q * cubicSym p (normNat q : EisensteinInt) *
        cubicSym q (normNat p : EisensteinInt) := by ring
    rw [this]; exact hrel2
  have hC_ne : C ≠ 0 := by intro h; rw [h, mul_zero] at h1; exact zero_ne_one h1
  exact mul_right_cancel₀ hC_ne (h2.trans h1.symm)

/-- For a split good primary prime `p` (i.e. `p ≠ conj p`), `normNat p` is a rational prime. -/
lemma natPrime_normNat_of_ne_conj {p : EisensteinInt} (hp : IsGoodPrime p) (hne : p ≠ conj p) :
    Nat.Prime (normNat p) := by
  have hpos := normNat_pos hp.ne_zero
  have hne1 : normNat p ≠ 1 := fun h => hp.2.1.not_unit (isUnit_iff_normNat_eq_one.mpr h)
  rw [Nat.prime_def_lt']
  refine ⟨by omega, fun d hd_ge hd_lt hd_dvd => ?_⟩
  rcases hd_dvd with ⟨k, hk⟩
  have hcast : p * conj p = (d : EisensteinInt) * (k : EisensteinInt) := by
    rw [mul_conj_eq_normNat, hk, Nat.cast_mul]
  have hdvd_either : p ∣ (d : EisensteinInt) ∨ p ∣ (k : EisensteinInt) :=
    hp.2.1.dvd_or_dvd ⟨conj p, hcast.symm⟩
  have hcontra : ∀ m : ℕ, 0 < m → m < normNat p → ¬ p ∣ (m : EisensteinInt) := by
    intro m hm_pos hm_lt hpm
    have hconj_pm : conj p ∣ (m : EisensteinInt) := by
      rcases hpm with ⟨c, hc⟩
      refine ⟨conj c, ?_⟩
      have h1 := congrArg conj hc
      simpa [conj_mul, conj_natCast] using h1
    have hcop : IsCoprime p (conj p) := by
      have hp' := isGoodPrime_conj hp
      have hnot_assoc : ¬ Associated p (conj p) := by
        rintro ⟨u, hu⟩
        have hlam : ¬ lam ∣ p := fun hl => by
          have h3 : (3 : EisensteinInt) ∣ (normNat p : EisensteinInt) := by
            have := normNat_dvd_of_dvd hl
            rw [normNat_lam] at this
            rcases this with ⟨t, ht⟩
            exact ⟨(t : EisensteinInt), by rw [ht, Nat.cast_mul]; rfl⟩
          have h3p : (3 : EisensteinInt) ∣ p - 1 := hp.1
          -- p ≡ 1 (mod 3), so lam ∤ p since lam ∣ 3!
          have hlam3 : lam ∣ (3 : EisensteinInt) := ⟨-lam, by ext <;> simp [lam]⟩
          have hlam1 : lam ∣ (1 : EisensteinInt) := by
            have : (1 : EisensteinInt) = p - (p - 1) := by ring
            rw [this]; exact dvd_sub hl (dvd_trans hlam3 h3p)
          have hnd := normNat_dvd_of_dvd hlam1
          rw [normNat_lam, normNat_one] at hnd
          omega
        have hu1 : u.val = 1 :=
          (existsUnique_unit_mul_isPrimary hlam).unique
            ⟨u.isUnit, by rw [mul_comm, hu]; exact hp'.1⟩ ⟨isUnit_one, by simpa using hp.1⟩
        exact hne (by simpa [hu1] using hu)
      exact (irreducible_iff_prime.mpr hp.2.1).coprime_iff_not_dvd.mpr fun h =>
        hnot_assoc (associated_of_dvd_dvd h (by
          rcases h with ⟨c, hc⟩
          have hnc : normNat c = 1 := by
            have := congrArg normNat hc
            rw [normNat_conj, normNat_mul] at this
            exact Nat.eq_of_mul_eq_mul_left (normNat_pos hp.ne_zero) (by simpa using this.symm)
          rcases isUnit_iff_exists_inv.mp (isUnit_iff_normNat_eq_one.mpr hnc) with ⟨c', hc'⟩
          exact ⟨c', by rw [hc, mul_assoc, hc', mul_one]⟩))
    have hmul_dvd : p * conj p ∣ (m : EisensteinInt) := hcop.mul_dvd hpm hconj_pm
    rw [mul_conj_eq_normNat] at hmul_dvd
    have hnd := normNat_dvd_of_dvd hmul_dvd
    rw [normNat_natCast, normNat_natCast] at hnd
    have hle : (normNat p) ^ 2 ≤ m ^ 2 := Nat.le_of_dvd (pow_pos hm_pos 2) hnd
    nlinarith
  rcases hdvd_either with h | h
  · exact hcontra d (by omega) hd_lt h
  · have hk_pos : 0 < k := by nlinarith
    have hk_lt : k < normNat p := by nlinarith
    exact hcontra k hk_pos hk_lt h

/-- Helper: `z = 1` if `z ∈ {1, ω, ω²}` and `conj z = z`. -/
lemma eq_one_of_mem_roots3_of_conj_eq {z : EisensteinInt}
    (hz : z = 1 ∨ z = omega ∨ z = omega ^ 2) (hconj : conj z = z) : z = 1 := by
  rcases hz with rfl | rfl | rfl
  · rfl
  · exfalso; exact (by decide : conj omega ≠ omega) hconj
  · exfalso; exact (by decide : conj (omega ^ 2) ≠ omega ^ 2) hconj

/-- Helper: `cubicSym p u = 1` if `¬ p ∣ u` and `starRingEnd ℂ (cubicSym p u) = cubicSym p u`. -/
lemma cubicSym_eq_one_of_conj_eq {p u : EisensteinInt} (hp : IsGoodPrime p) (hu : ¬ p ∣ u)
    (hconj : starRingEnd ℂ (cubicSym p u) = cubicSym p u) : cubicSym p u = 1 := by
  rw [cubicSym_eq_toComplex_cubicCharInt hp] at hconj ⊢
  rw [← toComplex_conj] at hconj
  have heq := toComplex_injective hconj
  have hmem := cubicCharInt_mem_roots3 hp (mt mkMod_eq_zero_iff.mp hu)
  rw [eq_one_of_mem_roots3_of_conj_eq hmem heq, map_one]

/-- **Conjugate-prime case of Cubic Reciprocity**: for any split good primary prime `p`
(`p ≠ conj p`), `cubicSym p (conj p) = 1`. -/
theorem cubicSym_conj_self {p : EisensteinInt} (hp : IsGoodPrime p) (hne : p ≠ conj p) :
    cubicSym p (conj p) = 1 := by
  have hr_prime : Nat.Prime (normNat p) := natPrime_normNat_of_ne_conj hp hne
  have h6 := six_dvd_normNat_sub_one hp
  have hr_ge7 : 7 ≤ normNat p := by
    have hne1 : normNat p ≠ 1 := hr_prime.ne_one
    have hpos := normNat_pos hp.ne_zero
    omega
  set m : ℤ := 2 * p.a - p.b
  have hsum_eq : p + conj p = (m : EisensteinInt) := by
    ext <;> simp [m]; ring
  have hm_mod3 : m % 3 ≠ 0 := by
    rcases hp.1 with ⟨k, hk⟩
    have ha := congrArg a hk
    have hb := congrArg b hk
    simp at ha hb
    omega
  have hm_ne0 : m ≠ 0 := by omega
  have hb_ne0 : p.b ≠ 0 := by
    intro hb0
    apply hne
    ext <;> simp [hb0]
  have hm_lt : m.natAbs < normNat p := by
    have h4 : 4 * normZ p = m ^ 2 + 3 * p.b ^ 2 := by
      simp only [normZ, m]; ring
    have hnz : (normNat p : ℤ) = normZ p := normNat_coe_int p
    have hsq : (m.natAbs : ℤ) ^ 2 = m ^ 2 := Int.natAbs_sq m
    have hb2 : 1 ≤ p.b ^ 2 := by
      have : 0 < p.b ^ 2 := sq_pos_of_ne_zero hb_ne0
      omega
    have hlt_sq : (m.natAbs : ℤ) ^ 2 < (normNat p : ℤ) ^ 2 := by nlinarith
    have hlt_z : (m.natAbs : ℤ) < (normNat p : ℤ) := by nlinarith
    exact Int.ofNat_lt.mp hlt_z
  have hred : cubicSym p (conj p) = cubicSym p (m.natAbs : EisensteinInt) := by
    rw [cubicSym_eq_toComplex_cubicCharInt hp, cubicSym_eq_toComplex_cubicCharInt hp]
    congr 1
    have hmk_eq : mkMod p (conj p) = mkMod p (m : EisensteinInt) := by
      rw [mkMod_eq_iff]
      refine ⟨-1, ?_⟩
      have : conj p - (m : EisensteinInt) = -p := by
        rw [← hsum_eq]; ring
      rw [this]; ring
    rw [hmk_eq]
    rcases Int.natAbs_eq m with hm_pos | hm_neg
    · have : (m : EisensteinInt) = (m.natAbs : EisensteinInt) := by
        ext
        · simp only [intCast_a, natCast_a]; exact hm_pos
        · simp
      rw [this]
    · have : (m : EisensteinInt) = (-1 : EisensteinInt) * (m.natAbs : EisensteinInt) := by
        ext
        · simp only [intCast_a, mul_a, neg_a, one_a, natCast_a, neg_b, one_b, natCast_b]
          linarith
        · simp
      rw [this, map_mul, cubicCharInt_mul hp, map_neg, map_one, cubicCharInt_neg_one hp, one_mul]
  rw [hred]
  have hmain : ∀ k : ℕ, 0 < k → ¬ 3 ∣ k → k < normNat p →
      (k : EisensteinInt) ∣ (p + conj p) → cubicSym p (k : EisensteinInt) = 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk_pos hk_ndvd3 hk_lt hk_dvd
      by_cases hk1 : k = 1
      · subst hk1; rw [Nat.cast_one, cubicSym, chi_prime hp, sexticSym_one hp, one_pow]
      obtain ⟨r, hr_nat, hr_dvd⟩ := Nat.exists_prime_and_dvd hk1
      rcases hr_dvd with ⟨k', hk'⟩
      have hr_pos : 0 < r := hr_nat.pos
      have hk'_pos : 0 < k' := by nlinarith
      have hk'_lt_k : k' < k := by have := hr_nat.two_le; nlinarith
      have hk'_ndvd3 : ¬ 3 ∣ k' := fun h => hk_ndvd3 (by rw [hk']; exact dvd_mul_of_dvd_right h r)
      have hr_ne3 : r ≠ 3 := fun h => hk_ndvd3 (by rw [hk', h]; exact dvd_mul_right 3 k')
      have hk'_dvd : (k' : EisensteinInt) ∣ (p + conj p) :=
        dvd_trans ⟨(r : EisensteinInt), by rw [hk', Nat.cast_mul, mul_comm]⟩ hk_dvd
      have hr_dvd_sum : (r : EisensteinInt) ∣ (p + conj p) :=
        dvd_trans ⟨(k' : EisensteinInt), by rw [hk', Nat.cast_mul]⟩ hk_dvd
      have hr_lt : r < normNat p := by
        have : r ≤ k := Nat.le_of_dvd hk_pos ⟨k', hk'⟩
        omega
      have hih : cubicSym p (k' : EisensteinInt) = 1 :=
        ih k' hk'_lt_k hk'_pos hk'_ndvd3 (by omega) hk'_dvd
      have hmul : cubicSym p (k : EisensteinInt) =
          cubicSym p (r : EisensteinInt) * cubicSym p (k' : EisensteinInt) := by
        rw [hk', Nat.cast_mul, cubicSym_eq_toComplex_cubicCharInt hp,
          cubicSym_eq_toComplex_cubicCharInt hp, cubicSym_eq_toComplex_cubicCharInt hp,
          map_mul, cubicCharInt_mul hp, map_mul]
      rw [hmul, hih, mul_one]
      by_cases hr2 : r = 2
      · subst hr2
        rw [Nat.cast_ofNat, cubicSym_eq_toComplex_cubicCharInt hp]
        have hmk2 : mkMod (-2) (p + conj p) = 0 := by
          rw [mkMod_eq_zero_iff]
          rcases hr_dvd_sum with ⟨c, hc⟩
          exact ⟨-c, by rw [Nat.cast_ofNat] at hc; linear_combination hc⟩
        have hp_eq_conj : mkMod (-2) p = mkMod (-2) (conj p) := by
          rw [mkMod_eq_iff]
          rcases hr_dvd_sum with ⟨c, hc⟩
          rw [Nat.cast_ofNat] at hc
          refine ⟨conj p - c, ?_⟩
          linear_combination hc
        have h1 := cubicCharInt_two_mod_two hp
        have h2 := cubicCharInt_two_mod_two (isGoodPrime_conj hp)
        have h3 : cubicCharInt (conj p) (mkMod (conj p) 2) =
            conj (cubicCharInt p (mkMod p 2)) := by
          have := cubicCharInt_conj hp 2
          rwa [show conj (2 : EisensteinInt) = 2 by decide] at this
        have hmk_eq : mkMod (-2) (conj (cubicCharInt p (mkMod p 2))) =
            mkMod (-2) (cubicCharInt p (mkMod p 2)) := by
          rw [← h3, h2, ← hp_eq_conj, h1]
        have h2_ne : mkMod p 2 ≠ 0 := mt mkMod_eq_zero_iff.mp hp.not_dvd_two
        have hmem := cubicCharInt_mem_roots3 hp h2_ne
        have hmem_conj : conj (cubicCharInt p (mkMod p 2)) = 1 ∨
            conj (cubicCharInt p (mkMod p 2)) = omega ∨
            conj (cubicCharInt p (mkMod p 2)) = omega ^ 2 := by
          rcases hmem with h | h | h <;> rw [h] <;> decide
        have hconj_eq := mkMod_neg_two_inj_roots3 hmem_conj hmem hmk_eq
        rw [eq_one_of_mem_roots3_of_conj_eq hmem hconj_eq, map_one]
      · have hr_cop_lam : ¬ lam ∣ (r : EisensteinInt) := by
          intro h
          have hnd := normNat_dvd_of_dvd h
          rw [normNat_lam, normNat_natCast] at hnd
          have h3r : 3 ∣ r := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hnd
          exact hr_ne3 ((hr_nat.eq_one_or_self_of_dvd 3 h3r).resolve_left (by norm_num)).symm
        by_cases hr_inert : Prime (r : EisensteinInt)
        · let q := primaryGen (r : EisensteinInt)
          have hq_prim : IsPrimary q := isPrimary_primaryGen hr_cop_lam
          have hq_assoc : Associated q (r : EisensteinInt) := associated_primaryGen hr_cop_lam
          have hq_prime : Prime q := hq_assoc.prime_iff.mpr hr_inert
          have hq_good : IsGoodPrime q := by
            refine ⟨hq_prim, hq_prime, fun h2q => ?_⟩
            have hnd := normNat_dvd_of_dvd h2q
            have hnq : normNat q = r ^ 2 := by
              rw [normNat_eq_of_associated hq_assoc, normNat_natCast]
            have hn2 : normNat (2 : EisensteinInt) = 4 := by decide
            rw [hnq, hn2] at hnd
            have h2r : 2 ∣ r := Nat.Prime.dvd_of_dvd_pow Nat.prime_two (dvd_trans (by norm_num) hnd)
            exact hr2 ((hr_nat.eq_one_or_self_of_dvd 2 h2r).resolve_left (by norm_num)).symm
          have hq_eq_pm : q = (r : EisensteinInt) ∨ q = -(r : EisensteinInt) := by
            rcases hq_assoc with ⟨u, hu⟩
            have hu_mem : u.val ∈ units6 := mem_units6_iff.mpr u.isUnit
            rcases hq_prim with ⟨c, hc⟩
            have hqa := congrArg a hc; have hqb := congrArg b hc; simp at hqa hqb
            simp only [units6, mem_insert, mem_singleton] at hu_mem
            rcases hu_mem with h | h | h | h | h | h
            · left; simpa [h] using hu
            · right; have := congrArg Neg.neg hu; simpa [h] using this
            · exfalso; rw [h] at hu; have hb' := congrArg b hu
              simp [omega] at hb'; omega
            · exfalso; rw [h] at hu; have hb' := congrArg b hu
              simp [omega] at hb'; omega
            · exfalso; rw [h] at hu; have hb' := congrArg b hu
              simp [sq, omega] at hb'; omega
            · exfalso; rw [h] at hu; have hb' := congrArg b hu
              simp [sq, omega] at hb'; omega
          have hq_conj : conj q = q := by
            rcases hq_eq_pm with h | h <;> rw [h] <;> ext <;> simp
          have hcop : Nat.Coprime (normNat p) (normNat q) := by
            have hnq : normNat q = r ^ 2 := by
              rw [normNat_eq_of_associated hq_assoc, normNat_natCast]
            rw [hnq]
            have hne_pr : normNat p ≠ r := by omega
            exact ((Nat.coprime_primes hr_prime hr_nat).mpr hne_pr).pow_right 2
          have hsym := cubicSym_symm_of_coprime_norm hp hq_good hcop
          have hq_dvd_sum : q ∣ (p + conj p) :=
            dvd_trans (hq_assoc.dvd_iff_dvd_left.mpr (dvd_refl _)) hr_dvd_sum
          have hnot_qp : ¬ q ∣ p := by
            intro h
            have hnd := normNat_dvd_of_dvd h
            have h1 : normNat q = 1 :=
              Nat.eq_one_of_dvd_one (hcop.symm ▸ Nat.dvd_gcd (dvd_refl (normNat q)) hnd)
            exact hq_prime.not_unit (isUnit_iff_normNat_eq_one.mpr h1)
          have hconj_sym : starRingEnd ℂ (cubicSym q p) = cubicSym q p := by
            rw [← cubicSym_conj hq_good, hq_conj]
            rw [cubicSym_eq_toComplex_cubicCharInt hq_good, cubicSym_eq_toComplex_cubicCharInt hq_good]
            congr 1
            have hmk : mkMod q (conj p) = mkMod q (-p) := by
              rw [mkMod_eq_iff, sub_neg_eq_add, add_comm]; exact hq_dvd_sum
            rw [hmk, map_neg, show -(mkMod q p) = (-1 : QuotMod q) * mkMod q p by ring,
              cubicCharInt_mul hq_good, cubicCharInt_neg_one hq_good, one_mul]
          have hqp1 : cubicSym q p = 1 := cubicSym_eq_one_of_conj_eq hq_good hnot_qp hconj_sym
          have hpq1 : cubicSym p q = 1 := hsym.trans hqp1
          rcases hq_eq_pm with h | h
          · rwa [← h]
          · rw [cubicSym_eq_toComplex_cubicCharInt hp] at hpq1 ⊢
            rw [h, map_neg, show -(mkMod p (r : EisensteinInt)) =
              (-1 : QuotMod p) * mkMod p (r : EisensteinInt) by ring,
              cubicCharInt_mul hp, cubicCharInt_neg_one hp, one_mul] at hpq1
            exact hpq1
        · have hr_not_unit : ¬ IsUnit (r : EisensteinInt) := by
            rw [isUnit_iff_normNat_eq_one, normNat_natCast]
            have := hr_nat.two_le; nlinarith
          have hr_ne0 : (r : EisensteinInt) ≠ 0 := by
            intro h; have := congrArg a h; simp at this; omega
          obtain ⟨q₀, hq₀_irred, hq₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hr_not_unit hr_ne0
          have hq₀_prime : Prime q₀ := irreducible_iff_prime.mp hq₀_irred
          have hq₀_nlam : ¬ lam ∣ q₀ := fun h => hr_cop_lam (dvd_trans h hq₀_dvd)
          let q₁ := primaryGen q₀
          have hq₁_prim : IsPrimary q₁ := isPrimary_primaryGen hq₀_nlam
          have hq₁_assoc : Associated q₁ q₀ := associated_primaryGen hq₀_nlam
          have hq₁_prime : Prime q₁ := hq₁_assoc.prime_iff.mpr hq₀_prime
          have hq₁_dvd : q₁ ∣ (r : EisensteinInt) := hq₁_assoc.dvd_iff_dvd_left.mpr hq₀_dvd
          have hq₁_norm : normNat q₁ = r := by
            have hnd := normNat_dvd_of_dvd hq₁_dvd
            rw [normNat_natCast] at hnd
            have hne1 : normNat q₁ ≠ 1 := fun h => hq₁_prime.not_unit (isUnit_iff_normNat_eq_one.mpr h)
            have hne_sq : normNat q₁ ≠ r ^ 2 := by
              intro hsq
              rcases hq₁_dvd with ⟨c, hc⟩
              have hnc : normNat c = 1 := by
                have := congrArg normNat hc
                rw [normNat_natCast, normNat_mul, hsq] at this
                exact Nat.eq_of_mul_eq_mul_left (pow_pos hr_pos 2) (by simpa using this.symm)
              have hu : IsUnit c := isUnit_iff_normNat_eq_one.mpr hnc
              have hassoc : Associated q₁ (r : EisensteinInt) := ⟨hu.unit, hc.symm⟩
              exact hr_inert (hassoc.prime_iff.mp hq₁_prime)
            rcases (Nat.dvd_prime_pow hr_nat).mp hnd with ⟨e, he_le, he_eq⟩
            interval_cases e
            · simp at he_eq; exact absurd he_eq hne1
            · simpa using he_eq
            · exact absurd he_eq hne_sq
          have hr_eq_mul : (r : EisensteinInt) = q₁ * conj q₁ := by
            rw [mul_conj_eq_normNat, hq₁_norm]
          have hq₁_good : IsGoodPrime q₁ := by
            refine ⟨hq₁_prim, hq₁_prime, fun h2q => ?_⟩
            have hnd := normNat_dvd_of_dvd h2q
            have hn2 : normNat (2 : EisensteinInt) = 4 := by decide
            rw [hq₁_norm, hn2] at hnd
            have h2r : 2 ∣ r := dvd_trans (by norm_num) hnd
            exact hr2 ((hr_nat.eq_one_or_self_of_dvd 2 h2r).resolve_left (by norm_num)).symm
          have hq₁c_good : IsGoodPrime (conj q₁) := isGoodPrime_conj hq₁_good
          have hcop_q₁ : Nat.Coprime (normNat p) (normNat q₁) := by
            rw [hq₁_norm]; exact (Nat.coprime_primes hr_prime hr_nat).mpr (by omega)
          have hcop_q₁c : Nat.Coprime (normNat p) (normNat (conj q₁)) := by
            rwa [normNat_conj]
          have hsym1 := cubicSym_symm_of_coprime_norm hp hq₁_good hcop_q₁
          have hsym2 := cubicSym_symm_of_coprime_norm hp hq₁c_good hcop_q₁c
          have hmul_r : cubicSym p (r : EisensteinInt) = cubicSym p q₁ * cubicSym p (conj q₁) := by
            rw [hr_eq_mul, cubicSym_eq_toComplex_cubicCharInt hp,
              cubicSym_eq_toComplex_cubicCharInt hp, cubicSym_eq_toComplex_cubicCharInt hp,
              map_mul, cubicCharInt_mul hp, map_mul]
          rw [hmul_r, hsym1, hsym2]
          have hq₁c_dvd_sum : conj q₁ ∣ (p + conj p) :=
            dvd_trans ⟨q₁, by rw [mul_comm, hr_eq_mul]⟩ hr_dvd_sum
          have hconj_eq : cubicSym (conj q₁) p = starRingEnd ℂ (cubicSym q₁ p) := by
            rw [← cubicSym_conj hq₁_good]
            rw [cubicSym_eq_toComplex_cubicCharInt hq₁c_good,
              cubicSym_eq_toComplex_cubicCharInt hq₁c_good]
            congr 1
            have hmk : mkMod (conj q₁) p = mkMod (conj q₁) (-conj p) := by
              rw [mkMod_eq_iff, sub_neg_eq_add]; exact hq₁c_dvd_sum
            rw [hmk, map_neg, show -(mkMod (conj q₁) (conj p)) =
              (-1 : QuotMod (conj q₁)) * mkMod (conj q₁) (conj p) by ring,
              cubicCharInt_mul hq₁c_good, cubicCharInt_neg_one hq₁c_good, one_mul]
          rw [hconj_eq, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have hnot_q₁p : ¬ q₁ ∣ p := by
            intro h
            have hnd := normNat_dvd_of_dvd h
            have h1 : normNat q₁ = 1 :=
              Nat.eq_one_of_dvd_one (hcop_q₁.symm ▸ Nat.dvd_gcd (dvd_refl (normNat q₁)) hnd)
            exact hq₁_prime.not_unit (isUnit_iff_normNat_eq_one.mpr h1)
          rw [cubicSym, chi_prime hq₁_good, norm_pow, norm_sexticSym_of_not_dvd hq₁_good hnot_q₁p]
          norm_num
  have hm_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm_ne0
  have hm_ndvd3 : ¬ 3 ∣ m.natAbs := by omega
  have hm_dvd_sum : (m.natAbs : EisensteinInt) ∣ (p + conj p) := by
    rw [hsum_eq]
    rcases Int.natAbs_eq m with h | h
    · refine ⟨1, ?_⟩; rw [mul_one]; ext
      · simp only [intCast_a, natCast_a]; exact h
      · simp
    · refine ⟨-1, ?_⟩; ext
      · simp only [intCast_a, mul_a, natCast_a, neg_a, one_a, natCast_b, neg_b, one_b]
        linarith
      · simp
  exact hmain m.natAbs hm_pos hm_ndvd3 hm_lt hm_dvd_sum

/-- **Eisenstein Cubic Reciprocity for ALL distinct good primary primes `p, q`**:
`cubicSym p q = cubicSym q p`. -/
theorem cubicSym_prime_symm {p q : EisensteinInt} (hp : IsGoodPrime p) (hq : IsGoodPrime q)
    (hne : p ≠ q) : cubicSym p q = cubicSym q p := by
  by_cases hconj : q = conj p
  · subst hconj
    rw [cubicSym_conj_self hp hne]
    have h1 := cubicSym_conj hp (conj p)
    rw [conj_conj, cubicSym_conj_self hp hne, map_one] at h1
    exact h1.symm
  · have hcop : Nat.Coprime (normNat p) (normNat q) := by
      by_contra hncop
      obtain ⟨r, hr_nat, hr_p, hr_q⟩ := Nat.Prime.not_coprime_iff_dvd.mp hncop
      have hr_not_u : ¬ IsUnit (r : EisensteinInt) := by
        rw [isUnit_iff_normNat_eq_one, normNat_natCast]; have := hr_nat.two_le; nlinarith
      have hr_ne0 : (r : EisensteinInt) ≠ 0 := fun h => hr_nat.ne_zero (by
        have := congrArg a h; simp at this; omega)
      have hp_dvd_r' : p ∣ (r : EisensteinInt) := by
        have hr_dvd_p : (r : EisensteinInt) ∣ p * conj p := by
          rw [mul_conj_eq_normNat]
          rcases hr_p with ⟨k, hk⟩
          exact ⟨(k : EisensteinInt), by rw [hk, Nat.cast_mul]⟩
        obtain ⟨q₁, hq₁_irred, hq₁_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hr_not_u hr_ne0
        have hq₁_prime := irreducible_iff_prime.mp hq₁_irred
        rcases hq₁_prime.dvd_or_dvd (dvd_trans hq₁_dvd hr_dvd_p) with h | h
        · exact (hq₁_irred.associated_of_dvd (irreducible_iff_prime.mpr hp.2.1) h).symm.dvd_iff_dvd_left.mpr hq₁_dvd
        · have h1 := (hq₁_irred.associated_of_dvd (irreducible_iff_prime.mpr (prime_conj hp.2.1)) h).symm.dvd_iff_dvd_left.mpr hq₁_dvd
          rcases h1 with ⟨c, hc⟩
          refine ⟨conj c, ?_⟩
          have := congrArg conj hc
          simpa [conj_mul, conj_conj, conj_natCast] using this
      have hq_dvd_r' : q ∣ (r : EisensteinInt) := by
        have hr_dvd_q : (r : EisensteinInt) ∣ q * conj q := by
          rw [mul_conj_eq_normNat]
          rcases hr_q with ⟨k, hk⟩
          exact ⟨(k : EisensteinInt), by rw [hk, Nat.cast_mul]⟩
        obtain ⟨q₁, hq₁_irred, hq₁_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hr_not_u hr_ne0
        have hq₁_prime := irreducible_iff_prime.mp hq₁_irred
        rcases hq₁_prime.dvd_or_dvd (dvd_trans hq₁_dvd hr_dvd_q) with h | h
        · exact (hq₁_irred.associated_of_dvd (irreducible_iff_prime.mpr hq.2.1) h).symm.dvd_iff_dvd_left.mpr hq₁_dvd
        · have h1 := (hq₁_irred.associated_of_dvd (irreducible_iff_prime.mpr (prime_conj hq.2.1)) h).symm.dvd_iff_dvd_left.mpr hq₁_dvd
          rcases h1 with ⟨c, hc⟩
          refine ⟨conj c, ?_⟩
          have := congrArg conj hc
          simpa [conj_mul, conj_conj, conj_natCast] using this
      have hqp_dvd : q ∣ p * conj p := by
        have hnp_dvd_r2 : normNat p ∣ r ^ 2 := by
          have := normNat_dvd_of_dvd hp_dvd_r'; rwa [normNat_natCast] at this
        rcases (Nat.dvd_prime_pow hr_nat).mp hnp_dvd_r2 with ⟨e, he_le, he_eq⟩
        have hne1 : normNat p ≠ 1 := fun h => hp.2.1.not_unit (isUnit_iff_normNat_eq_one.mpr h)
        interval_cases e
        · simp at he_eq; exact absurd he_eq hne1
        · rw [pow_one] at he_eq; rw [mul_conj_eq_normNat, he_eq]; exact hq_dvd_r'
        · rw [mul_conj_eq_normNat, he_eq]
          exact dvd_trans hq_dvd_r' ⟨(r : EisensteinInt), by rw [sq, Nat.cast_mul]⟩
      have hlam_of_primary : ∀ x : EisensteinInt, IsPrimary x → ¬ lam ∣ x := fun x hx hl => by
        have hlam3 : lam ∣ (3 : EisensteinInt) := ⟨-lam, by ext <;> simp [lam]⟩
        have hlam1 : lam ∣ (1 : EisensteinInt) := by
          have : (1 : EisensteinInt) = x - (x - 1) := by ring
          rw [this]; exact dvd_sub hl (dvd_trans hlam3 hx)
        have hnd := normNat_dvd_of_dvd hlam1
        rw [normNat_lam, normNat_one] at hnd; omega
      rcases hq.2.1.dvd_or_dvd hqp_dvd with h | h
      · have hassoc := (irreducible_iff_prime.mpr hq.2.1).associated_of_dvd
          (irreducible_iff_prime.mpr hp.2.1) h
        rcases hassoc with ⟨u, hu⟩
        have hu1 : u.val = 1 :=
          (existsUnique_unit_mul_isPrimary (hlam_of_primary q hq.1)).unique
            ⟨u.isUnit, by rw [mul_comm, hu]; exact hp.1⟩ ⟨isUnit_one, by simpa using hq.1⟩
        exact hne (by simpa [hu1] using hu.symm)
      · have hassoc := (irreducible_iff_prime.mpr hq.2.1).associated_of_dvd
          (irreducible_iff_prime.mpr (prime_conj hp.2.1)) h
        rcases hassoc with ⟨u, hu⟩
        have hpc := isGoodPrime_conj hp
        have hu1 : u.val = 1 :=
          (existsUnique_unit_mul_isPrimary (hlam_of_primary q hq.1)).unique
            ⟨u.isUnit, by rw [mul_comm, hu]; exact hpc.1⟩ ⟨isUnit_one, by simpa using hq.1⟩
        exact hconj (by simpa [hu1] using hu)
    exact cubicSym_symm_of_coprime_norm hp hq hcop

/-! ### 4. Composite multiplicativity, full Eisenstein Cubic Reciprocity, and `chi a 4` mod `2𝒪` -/

/-- Multiplicativity of `chi` in the modulus for primary elements: `chi (a * b) u = chi a u * chi b u`.
Note: holds for ALL primary `a, b` (even without coprimality!). -/
theorem chi_mul_left {a b : EisensteinInt} (ha : IsPrimary a) (hb : IsPrimary b)
    (u : EisensteinInt) : chi (a * b) u = chi a u * chi b u := by
  unfold chi primeExp
  have hab : IsPrimary (a * b) := ha.mul hb
  have hnf : UniqueFactorizationMonoid.normalizedFactors (a * b) =
      UniqueFactorizationMonoid.normalizedFactors a +
      UniqueFactorizationMonoid.normalizedFactors b :=
    UniqueFactorizationMonoid.normalizedFactors_mul ha.ne_zero hb.ne_zero
  have hsub_a : primaryPrimesOf a ⊆ primaryPrimesOf (a * b) := by
    intro p hp
    rw [mem_primaryPrimesOf_iff ha] at hp
    rw [mem_primaryPrimesOf_iff hab]
    exact ⟨hp.1, hp.2.1, dvd_mul_of_dvd_left hp.2.2 b⟩
  have hsub_b : primaryPrimesOf b ⊆ primaryPrimesOf (a * b) := by
    intro p hp
    rw [mem_primaryPrimesOf_iff hb] at hp
    rw [mem_primaryPrimesOf_iff hab]
    exact ⟨hp.1, hp.2.1, dvd_mul_of_dvd_right hp.2.2 a⟩
  have hzero_of_not_mem : ∀ {x p : EisensteinInt}, IsPrimary x → p ∉ primaryPrimesOf x →
      p.IsPrimary → Prime p →
      (UniqueFactorizationMonoid.normalizedFactors x).count (normalize p) = 0 := by
    intro x p hx hnot hp_prim hp_prime
    rw [Multiset.count_eq_zero]
    intro hmem
    apply hnot
    rw [mem_primaryPrimesOf_iff hx]
    have hdvd_norm : normalize p ∣ x :=
      UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem
    exact ⟨hp_prim, hp_prime, dvd_trans (associated_normalize p).dvd hdvd_norm⟩
  have hprod_a : ∏ p ∈ primaryPrimesOf a,
      (sexticSym u p) ^ ((UniqueFactorizationMonoid.normalizedFactors a).count (normalize p)) =
      ∏ p ∈ primaryPrimesOf (a * b),
      (sexticSym u p) ^ ((UniqueFactorizationMonoid.normalizedFactors a).count (normalize p)) := by
    refine Finset.prod_subset hsub_a fun p hp hnot => ?_
    obtain ⟨hp_prim, hp_prime, _⟩ := (mem_primaryPrimesOf_iff hab).mp hp
    rw [hzero_of_not_mem ha hnot hp_prim hp_prime, pow_zero]
  have hprod_b : ∏ p ∈ primaryPrimesOf b,
      (sexticSym u p) ^ ((UniqueFactorizationMonoid.normalizedFactors b).count (normalize p)) =
      ∏ p ∈ primaryPrimesOf (a * b),
      (sexticSym u p) ^ ((UniqueFactorizationMonoid.normalizedFactors b).count (normalize p)) := by
    refine Finset.prod_subset hsub_b fun p hp hnot => ?_
    obtain ⟨hp_prim, hp_prime, _⟩ := (mem_primaryPrimesOf_iff hab).mp hp
    rw [hzero_of_not_mem hb hnot hp_prim hp_prime, pow_zero]
  rw [hprod_a, hprod_b, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [hnf, Multiset.count_add, pow_add]

lemma cubicSym_one_left (u : EisensteinInt) : cubicSym 1 u = 1 := by
  simp [cubicSym, chi_one]

lemma cubicSym_one_right {n : EisensteinInt} (hn : IsPrimary n) (h2 : ¬ (2 : EisensteinInt) ∣ n) :
    cubicSym n 1 = 1 := by
  unfold cubicSym chi
  have hprod : ∏ p ∈ primaryPrimesOf n, sexticSym 1 p ^ primeExp p n = 1 := by
    refine Finset.prod_eq_one fun p hp => ?_
    obtain ⟨hp_prim, hp_prime, hp_dvd⟩ := (mem_primaryPrimesOf_iff hn).mp hp
    have hp_good : IsGoodPrime p := ⟨hp_prim, hp_prime, fun h => h2 (h.trans hp_dvd)⟩
    rw [sexticSym_one hp_good, one_pow]
  rw [hprod, one_pow]

lemma cubicSym_mul_left {a b : EisensteinInt} (ha : IsPrimary a) (hb : IsPrimary b)
    (u : EisensteinInt) : cubicSym (a * b) u = cubicSym a u * cubicSym b u := by
  unfold cubicSym
  rw [chi_mul_left ha hb, mul_pow]

lemma cubicSym_mul_right {n : EisensteinInt} (hn : IsPrimary n) (h2 : ¬ (2 : EisensteinInt) ∣ n)
    (u v : EisensteinInt) : cubicSym n (u * v) = cubicSym n u * cubicSym n v := by
  unfold cubicSym
  rw [chi_mul_right hn h2, mul_pow]

/-- Strong-induction helper on `normNat`: every primary element `a` with `¬ 2 ∣ a` is either `1`
or `p * a'` with `IsGoodPrime p`, `IsPrimary a'`, `¬ 2 ∣ a'`, and `normNat a' < normNat a`. -/
lemma eq_one_or_goodPrime_mul {a : EisensteinInt} (ha : IsPrimary a)
    (h2a : ¬ (2 : EisensteinInt) ∣ a) :
    a = 1 ∨ ∃ p a', IsGoodPrime p ∧ IsPrimary a' ∧ ¬ (2 : EisensteinInt) ∣ a' ∧
      a = p * a' ∧ normNat a' < normNat a := by
  by_cases ha1 : a = 1
  · left; exact ha1
  · right
    have hnot_u : ¬ IsUnit a := by
      intro hu
      have h1nlam : ¬ lam ∣ (1 : EisensteinInt) := by
        intro h; have := normNat_dvd_of_dvd h; rw [normNat_lam, normNat_one] at this; omega
      have hu1 : (1 : EisensteinInt) = a :=
        (existsUnique_unit_mul_isPrimary h1nlam).unique
          ⟨isUnit_one, by simpa using isPrimary_one⟩ ⟨hu, by simpa using ha⟩
      exact ha1 hu1.symm
    obtain ⟨p₀, hp₀_irred, hp₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnot_u ha.ne_zero
    have hp₀_prime : Prime p₀ := irreducible_iff_prime.mp hp₀_irred
    have hp₀_nlam : ¬ lam ∣ p₀ := fun h => ha.not_lam_dvd (h.trans hp₀_dvd)
    let p := primaryGen p₀
    have hp_prim : IsPrimary p := isPrimary_primaryGen hp₀_nlam
    have hp_assoc : Associated p p₀ := associated_primaryGen hp₀_nlam
    have hp_prime : Prime p := hp_assoc.prime_iff.mpr hp₀_prime
    have hp_dvd : p ∣ a := hp_assoc.dvd_iff_dvd_left.mpr hp₀_dvd
    have hp_good : IsGoodPrime p := ⟨hp_prim, hp_prime, fun h => h2a (h.trans hp_dvd)⟩
    rcases hp_dvd with ⟨a', ha'⟩
    have ha'_prim : IsPrimary a' := isPrimary_of_mul_left hp_prim (ha' ▸ ha)
    have h2a' : ¬ (2 : EisensteinInt) ∣ a' := fun h => h2a (ha' ▸ dvd_mul_of_dvd_right h p)
    have hlt : normNat a' < normNat a := by
      rw [ha', normNat_mul]
      have hpa'_pos : 0 < normNat a' := normNat_pos ha'_prim.ne_zero
      have hp_gt1 : 1 < normNat p := by
        have hpos := normNat_pos hp_good.ne_zero
        have hne1 : normNat p ≠ 1 := fun h => hp_prime.not_unit (isUnit_iff_normNat_eq_one.mpr h)
        omega
      nlinarith
    exact ⟨p, a', hp_good, ha'_prim, h2a', ha', hlt⟩

/-- **Full Eisenstein Cubic Reciprocity**: for all coprime primary `a, b` not divisible by `2`,
`cubicSym a b = cubicSym b a`. -/
theorem cubicSym_symm {a b : EisensteinInt} (ha : IsPrimary a) (hb : IsPrimary b)
    (h2a : ¬ (2 : EisensteinInt) ∣ a) (h2b : ¬ (2 : EisensteinInt) ∣ b)
    (hcop : IsCoprime a b) : cubicSym a b = cubicSym b a := by
  -- Induction on normNat a + normNat b.
  suffices h : ∀ N : ℕ, ∀ a b : EisensteinInt, normNat a + normNat b ≤ N →
      IsPrimary a → IsPrimary b → ¬ (2 : EisensteinInt) ∣ a → ¬ (2 : EisensteinInt) ∣ b →
      IsCoprime a b → cubicSym a b = cubicSym b a from
    h (normNat a + normNat b) a b le_rfl ha hb h2a h2b hcop
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro a b hN ha hb h2a h2b hcop
    rcases eq_one_or_goodPrime_mul ha h2a with rfl | ⟨p, a', hp, ha', h2a', rfl, hlt_a⟩
    · rw [cubicSym_one_left, cubicSym_one_right hb h2b]
    · rcases eq_one_or_goodPrime_mul hb h2b with rfl | ⟨q, b', hq, hb', h2b', rfl, hlt_b⟩
      · rw [cubicSym_one_right (hp.1.mul ha') h2a, cubicSym_one_left]
      · -- Both a = p * a' and b = q * b'.
        have hcop_pq : IsCoprime p q := (hcop.of_mul_left_left).of_mul_right_left
        have hcop_pb' : IsCoprime p b' := (hcop.of_mul_left_left).of_mul_right_right
        have hcop_a'q : IsCoprime a' q := (hcop.of_mul_left_right).of_mul_right_left
        have hcop_a'b' : IsCoprime a' b' := (hcop.of_mul_left_right).of_mul_right_right
        have hpq_ne : p ≠ q := by
          rintro rfl
          exact hp.2.1.not_unit (isCoprime_self.mp hcop_pq)
        have h1 : cubicSym p q = cubicSym q p := cubicSym_prime_symm hp hq hpq_ne
        have h2 : cubicSym p b' = cubicSym b' p :=
          ih (normNat p + normNat b') (by
            have : normNat p ≤ normNat (p * a') := by
              rw [normNat_mul]; exact Nat.le_mul_of_pos_right _ (normNat_pos ha'.ne_zero)
            omega) p b' le_rfl hp.1 hb' hp.2.2 h2b' hcop_pb'
        have h3 : cubicSym a' q = cubicSym q a' :=
          ih (normNat a' + normNat q) (by
            have : normNat q ≤ normNat (q * b') := by
              rw [normNat_mul]; exact Nat.le_mul_of_pos_right _ (normNat_pos hb'.ne_zero)
            omega) a' q le_rfl ha' hq.1 h2a' hq.2.2 hcop_a'q
        have h4 : cubicSym a' b' = cubicSym b' a' :=
          ih (normNat a' + normNat b') (by omega) a' b' le_rfl ha' hb' h2a' h2b' hcop_a'b'
        rw [cubicSym_mul_left hp.1 ha', cubicSym_mul_left hq.1 hb',
          cubicSym_mul_right hp.1 hp.2.2, cubicSym_mul_right ha' h2a',
          cubicSym_mul_right hq.1 hq.2.2, cubicSym_mul_right hb' h2b',
          h1, h2, h3, h4]
        ring

/-- Explicit cube root of unity mod `2𝒪` for `chi a 4`:
for any good primary prime `p`, `sexticSym 4 p = cubicSym p 2`. -/
lemma sexticSym_four_eq_cubicSym_two {p : EisensteinInt} (hp : IsGoodPrime p) :
    sexticSym 4 p = cubicSym p 2 := by
  have h4 : (4 : EisensteinInt) = 2 * 2 := by decide
  rw [h4, sexticSym_mul hp, ← sq, cubicSym, chi_prime hp]

/-- For every primary `a` coprime to `2`, `chi a 4` depends only on `a mod 2𝒪`:
specifically, if `mkMod (-2) a = mkMod (-2) b` for primary `a, b` coprime to `2`,
then `chi a 4 = chi b 4`. -/
theorem chi_four_eq_of_mkMod_neg_two_eq {a b : EisensteinInt} (ha : IsPrimary a) (hb : IsPrimary b)
    (h2a : ¬ (2 : EisensteinInt) ∣ a) (h2b : ¬ (2 : EisensteinInt) ∣ b)
    (hmod : mkMod (-2) a = mkMod (-2) b) : chi a 4 = chi b 4 := by
  -- Show there is a unique z ∈ {1, ω, ω²} with mkMod (-2) z = mkMod (-2) a and chi a 4 = toComplex z.
  have hex : ∀ x : EisensteinInt, IsPrimary x → ¬ (2 : EisensteinInt) ∣ x →
      ∃ z : EisensteinInt, (z = 1 ∨ z = omega ∨ z = omega ^ 2) ∧
        mkMod (-2) z = mkMod (-2) x ∧ chi x 4 = toComplex z := by
    intro x
    induction hN : normNat x using Nat.strong_induction_on generalizing x with
    | h N ih =>
      intro hx h2x
      rcases eq_one_or_goodPrime_mul hx h2x with rfl | ⟨p, x', hp, hx', h2x', rfl, hlt⟩
      · exact ⟨1, Or.inl rfl, rfl, by rw [chi_one, map_one]⟩
      · obtain ⟨z', hz'_mem, hz'_mod, hz'_chi⟩ := ih (normNat x') (hN ▸ hlt) x' rfl hx' h2x'
        set zp := cubicCharInt p (mkMod p 2)
        have hzp_mem : zp = 1 ∨ zp = omega ∨ zp = omega ^ 2 :=
          cubicCharInt_mem_roots3 hp (mt mkMod_eq_zero_iff.mp hp.not_dvd_two)
        have hzp_mod : mkMod (-2) zp = mkMod (-2) p := cubicCharInt_two_mod_two hp
        have hzp_chi : chi p 4 = toComplex zp := by
          rw [chi_prime hp, sexticSym_four_eq_cubicSym_two hp,
            cubicSym_eq_toComplex_cubicCharInt hp]
        refine ⟨zp * z', ?_, ?_, ?_⟩
        · rcases hzp_mem with h1 | h1 | h1 <;> rcases hz'_mem with h2 | h2 | h2 <;>
            rw [h1, h2] <;> decide
        · rw [map_mul, hzp_mod, hz'_mod, ← map_mul]
        · rw [chi_mul_left hp.1 hx', hzp_chi, hz'_chi, map_mul]
  obtain ⟨za, hza_mem, hza_mod, hza_chi⟩ := hex a ha h2a
  obtain ⟨zb, hzb_mem, hzb_mod, hzb_chi⟩ := hex b hb h2b
  have hzeq : za = zb := mkMod_neg_two_inj_roots3 hza_mem hzb_mem (hza_mod.trans (hmod.trans hzb_mod.symm))
  rw [hza_chi, hzb_chi, hzeq]

end EisensteinInt
end QuasiRiemannHypothesis
