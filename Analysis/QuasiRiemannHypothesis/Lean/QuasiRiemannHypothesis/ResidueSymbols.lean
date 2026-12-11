import QuasiRiemannHypothesis.EisensteinArithmetic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.MulChar.Basic

/-!
# Residue Rings, Sextic/Cubic/Quadratic Symbols, and Ray Class Characters on `ℤ[ω]`

This module develops:

* `QuotMod n := EisensteinInt ⧸ Ideal.span {n}`, proved finite of cardinality `normNat n`
  for every `n ≠ 0` (`card_quotMod_eq_normNat`), and a finite field when `n` is prime.
* For primary prime `p` with `¬ (2 : EisensteinInt) ∣ p`:
  - `6 ∣ normNat p - 1` (`six_dvd_normNat_sub_one`),
  - `sexticSym u p : ℂ` (`(u/p)_6`), the unique 6th root of unity in `ℂ` congruent to
    `u ^ ((N(p) - 1) / 6)` modulo `p` (and `0` when `p ∣ u`).
* Multiplicative extension `chi n u : ℂ` (`χ_n(u) = (u/n)_6`, with `χ_1(u) = 1`),
  `cubicSym n u := (chi n u) ^ 2`, and `quadSym n u := (chi n u) ^ 3`.
* Ray class groups `RayClassGroup m` and finite-order Hecke / ray class characters
  `RayClassChar m` on `K = ℚ(√-3)` with finite-group character orthogonality.
-/

noncomputable section

open Finset Ideal
open scoped Classical

namespace QuasiRiemannHypothesis
namespace EisensteinInt

/-! ### Finite quotient rings `𝒪 / (n)` and their cardinality `N(n)` -/

/-- The quotient ring `𝒪 / (n)`. -/
abbrev QuotMod (n : EisensteinInt) : Type := EisensteinInt ⧸ Ideal.span ({n} : Set EisensteinInt)

/-- The canonical projection `𝒪 →+* 𝒪 / (n)`. -/
abbrev mkMod (n : EisensteinInt) : EisensteinInt →+* QuotMod n :=
  Ideal.Quotient.mk (Ideal.span ({n} : Set EisensteinInt))

lemma mkMod_eq_zero_iff {n x : EisensteinInt} : mkMod n x = 0 ↔ n ∣ x := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

lemma mkMod_eq_iff {n x y : EisensteinInt} : mkMod n x = mkMod n y ↔ n ∣ (x - y) := by
  rw [← sub_eq_zero, ← map_sub, mkMod_eq_zero_iff]

/-- For a positive natural number `m`, `𝒪 / (m) ≃ ZMod m × ZMod m` as a type. -/
def quotModNatEquiv {m : ℕ} (hm : m ≠ 0) : QuotMod (m : EisensteinInt) ≃ ZMod m × ZMod m := by
  haveI : NeZero m := ⟨hm⟩
  let f : EisensteinInt →+ ZMod m × ZMod m :=
    { toFun := fun x => ((x.a : ZMod m), (x.b : ZMod m))
      map_zero' := by simp
      map_add' := fun x y => by ext <;> simp }
  have hker : ∀ x : EisensteinInt, x ∈ Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt) →
      f x = 0 := by
    intro x hx
    rw [Ideal.mem_span_singleton] at hx
    rcases hx with ⟨k, rfl⟩
    ext
    · change (((m : EisensteinInt) * k).a : ZMod m) = 0
      simp [mul_a]
    · change (((m : EisensteinInt) * k).b : ZMod m) = 0
      simp [mul_b]
  let g : QuotMod (m : EisensteinInt) → ZMod m × ZMod m :=
    QuotientAddGroup.lift (Ideal.span ({(m : EisensteinInt)} : Set EisensteinInt)).toAddSubgroup f hker
  have hg_mk : ∀ x : EisensteinInt, g (mkMod (m : EisensteinInt) x) = ((x.a : ZMod m), (x.b : ZMod m)) :=
    fun _ => rfl
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    rcases Ideal.Quotient.mk_surjective q₁ with ⟨x, rfl⟩
    rcases Ideal.Quotient.mk_surjective q₂ with ⟨y, rfl⟩
    rw [hg_mk, hg_mk, Prod.mk.injEq] at hq
    have hfa : ((x.a - y.a : ℤ) : ZMod m) = 0 := by rw [Int.cast_sub, sub_eq_zero]; exact hq.1
    have hfb : ((x.b - y.b : ℤ) : ZMod m) = 0 := by rw [Int.cast_sub, sub_eq_zero]; exact hq.2
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hfa hfb
    rcases hfa with ⟨ka, hka⟩
    rcases hfb with ⟨kb, hkb⟩
    rw [mkMod_eq_iff]
    refine ⟨⟨ka, kb⟩, ?_⟩
    ext <;> simp [mul_a, mul_b, hka, hkb]
  · intro p
    refine ⟨mkMod (m : EisensteinInt) ⟨p.1.val, p.2.val⟩, ?_⟩
    rw [hg_mk]
    ext <;> simp

/-- `𝒪 / (n)` is finite for every nonzero `n`. -/
lemma finite_quotMod {n : EisensteinInt} (hn : n ≠ 0) : Finite (QuotMod n) := by
  have hN : normNat n ≠ 0 := (normNat_pos hn).ne'
  haveI : NeZero (normNat n) := ⟨hN⟩
  have hfinN : Finite (QuotMod (normNat n : EisensteinInt)) :=
    Finite.of_equiv _ (quotModNatEquiv hN).symm
  have hdvd : n ∣ (normNat n : EisensteinInt) := by
    refine ⟨conj n, ?_⟩
    rw [mul_conj, ← normNat_coe_int, Int.cast_natCast]
  have hle : Ideal.span ({(normNat n : EisensteinInt)} : Set EisensteinInt) ≤
      Ideal.span ({n} : Set EisensteinInt) :=
    Ideal.span_singleton_le_span_singleton.mpr hdvd
  exact Finite.of_surjective (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)

noncomputable instance fintypeQuotMod {n : EisensteinInt} [Fact (n ≠ 0)] :
    Fintype (QuotMod n) :=
  @Fintype.ofFinite _ (finite_quotMod Fact.out)

/-- Cardinality of `𝒪 / (m)` for `m : ℕ`, `m ≠ 0`, is `m²`. -/
lemma natCard_quotMod_nat {m : ℕ} (hm : m ≠ 0) :
    Nat.card (QuotMod (m : EisensteinInt)) = m ^ 2 := by
  haveI : NeZero m := ⟨hm⟩
  rw [Nat.card_congr (quotModNatEquiv hm), Nat.card_prod, Nat.card_zmod, sq]

/-- Conjugation induces an equivalence `𝒪 / (n) ≃ 𝒪 / (conj n)`. -/
def quotModConjEquiv (n : EisensteinInt) : QuotMod n ≃ QuotMod (conj n) := by
  let φ : EisensteinInt →+* QuotMod (conj n) :=
    (mkMod (conj n)).comp
      { toFun := conj
        map_one' := conj_one
        map_mul' := conj_mul
        map_zero' := conj_zero
        map_add' := conj_add }
  have hφ : ∀ x ∈ Ideal.span ({n} : Set EisensteinInt), φ x = 0 := by
    intro x hx
    rw [Ideal.mem_span_singleton] at hx
    rcases hx with ⟨k, rfl⟩
    change mkMod (conj n) (conj (n * k)) = 0
    rw [mkMod_eq_zero_iff, conj_mul]
    exact dvd_mul_right _ _
  let ψ : EisensteinInt →+* QuotMod n :=
    (mkMod n).comp
      { toFun := conj
        map_one' := conj_one
        map_mul' := conj_mul
        map_zero' := conj_zero
        map_add' := conj_add }
  have hψ : ∀ x ∈ Ideal.span ({conj n} : Set EisensteinInt), ψ x = 0 := by
    intro x hx
    rw [Ideal.mem_span_singleton] at hx
    rcases hx with ⟨k, rfl⟩
    change mkMod n (conj (conj n * k)) = 0
    rw [mkMod_eq_zero_iff, conj_mul, conj_conj]
    exact dvd_mul_right _ _
  exact
    { toFun := Ideal.Quotient.lift _ φ hφ
      invFun := Ideal.Quotient.lift _ ψ hψ
      left_inv := fun q => by
        rcases Ideal.Quotient.mk_surjective q with ⟨x, rfl⟩
        change mkMod n (conj (conj x)) = mkMod n x
        rw [conj_conj]
      right_inv := fun q => by
        rcases Ideal.Quotient.mk_surjective q with ⟨x, rfl⟩
        change mkMod (conj n) (conj (conj x)) = mkMod (conj n) x
        rw [conj_conj] }

/-- Multiplicativity of quotient cardinalities: `|𝒪/(x*y)| = |𝒪/(x)| * |𝒪/(y)|` for `x, y ≠ 0`. -/
lemma natCard_quotMod_mul {x y : EisensteinInt} (hx : x ≠ 0) (hy : y ≠ 0) :
    Nat.card (QuotMod (x * y)) = Nat.card (QuotMod x) * Nat.card (QuotMod y) := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  haveI : Finite (QuotMod (x * y)) := finite_quotMod hxy
  haveI : Finite (QuotMod x) := finite_quotMod hx
  haveI : Finite (QuotMod y) := finite_quotMod hy
  -- Projection π : 𝒪/(xy) →+ 𝒪/(x) is surjective with kernel isomorphic to 𝒪/(y).
  have hle : Ideal.span ({x * y} : Set EisensteinInt) ≤ Ideal.span ({x} : Set EisensteinInt) :=
    Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right x y)
  let π : QuotMod (x * y) →+ QuotMod x := (Ideal.Quotient.factor hle).toAddMonoidHom
  have hsurj : Function.Surjective π := Ideal.Quotient.factor_surjective hle
  -- Map ι : 𝒪/(y) →+ ker π sending [z] ↦ [x * z].
  let ι0 : EisensteinInt →+ QuotMod (x * y) :=
    { toFun := fun z => mkMod (x * y) (x * z)
      map_zero' := by simp
      map_add' := fun a b => by rw [mul_add, map_add] }
  have hker0 : ∀ z ∈ Ideal.span ({y} : Set EisensteinInt), ι0 z = 0 := by
    intro z hz
    rw [Ideal.mem_span_singleton] at hz
    rcases hz with ⟨k, rfl⟩
    change mkMod (x * y) (x * (y * k)) = 0
    rw [mkMod_eq_zero_iff, ← mul_assoc]
    exact dvd_mul_right _ _
  let ι : QuotMod y →+ QuotMod (x * y) :=
    QuotientAddGroup.lift (Ideal.span ({y} : Set EisensteinInt)).toAddSubgroup ι0 hker0
  have hι_mem : ∀ q : QuotMod y, ι q ∈ π.ker := by
    intro q
    rcases Ideal.Quotient.mk_surjective q with ⟨z, rfl⟩
    change mkMod x (x * z) = 0
    rw [mkMod_eq_zero_iff]
    exact dvd_mul_right x z
  have heKer_bij : Function.Bijective (fun q : QuotMod y => (⟨ι q, hι_mem q⟩ : π.ker)) := by
    constructor
    · intro q₁ q₂ hq
      rcases Ideal.Quotient.mk_surjective q₁ with ⟨z₁, rfl⟩
      rcases Ideal.Quotient.mk_surjective q₂ with ⟨z₂, rfl⟩
      have heq : mkMod (x * y) (x * z₁) = mkMod (x * y) (x * z₂) := congrArg Subtype.val hq
      rw [mkMod_eq_iff, ← mul_sub] at heq
      rcases heq with ⟨k, hk⟩
      have hsub : z₁ - z₂ = y * k := mul_left_cancel₀ hx (by rw [hk, mul_assoc])
      rw [mkMod_eq_iff]
      exact ⟨k, hsub⟩
    · rintro ⟨q, hq⟩
      rcases Ideal.Quotient.mk_surjective q with ⟨z, rfl⟩
      have hxz : x ∣ z := mkMod_eq_zero_iff.mp hq
      rcases hxz with ⟨w, rfl⟩
      refine ⟨mkMod y w, Subtype.ext rfl⟩
  let eKer : QuotMod y ≃ π.ker := Equiv.ofBijective _ heKer_bij
  have hcard_ker : Nat.card π.ker = Nat.card (QuotMod y) := (Nat.card_congr eKer).symm
  have hcard_quot : Nat.card (QuotMod (x * y) ⧸ π.ker) = Nat.card (QuotMod x) :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hsurj).toEquiv
  have hmul : Nat.card (QuotMod (x * y)) = Nat.card (QuotMod (x * y) ⧸ π.ker) * Nat.card π.ker :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup π.ker
  rw [hmul, hcard_quot, hcard_ker]

/-- **Main cardinality theorem**: `|𝒪 / (n)| = N(n)` for every nonzero `n ∈ ℤ[ω]`. -/
theorem natCard_quotMod_eq_normNat {n : EisensteinInt} (hn : n ≠ 0) :
    Nat.card (QuotMod n) = normNat n := by
  have hconj_ne : conj n ≠ 0 := by
    intro h; apply hn; have := congrArg conj h; simpa using this
  have hsq : Nat.card (QuotMod n) ^ 2 = normNat n ^ 2 := by
    calc Nat.card (QuotMod n) ^ 2
        = Nat.card (QuotMod n) * Nat.card (QuotMod n) := sq _
      _ = Nat.card (QuotMod n) * Nat.card (QuotMod (conj n)) := by
            rw [Nat.card_congr (quotModConjEquiv n)]
      _ = Nat.card (QuotMod (n * conj n)) := (natCard_quotMod_mul hn hconj_ne).symm
      _ = Nat.card (QuotMod (normNat n : EisensteinInt)) := by
            rw [mul_conj, ← normNat_coe_int, Int.cast_natCast]
      _ = normNat n ^ 2 := natCard_quotMod_nat (normNat_pos hn).ne'
  exact (Nat.pow_left_injective (by norm_num : 2 ≠ 0)) hsq

/-! ### Residue field for primary primes `p ∤ 6` and the sextic residue symbol -/

/-- Predicate for a primary prime coprime to `6` (i.e. `p` primary prime and `2 ∤ p`). -/
def IsGoodPrime (p : EisensteinInt) : Prop :=
  IsPrimary p ∧ Prime p ∧ ¬ (2 : EisensteinInt) ∣ p

lemma IsGoodPrime.ne_zero {p : EisensteinInt} (hp : IsGoodPrime p) : p ≠ 0 := hp.1.ne_zero
lemma IsGoodPrime.not_lam_dvd {p : EisensteinInt} (hp : IsGoodPrime p) : ¬ lam ∣ p := hp.1.not_lam_dvd

/-- For a prime `p`, `𝒪 / (p)` is a field. -/
noncomputable abbrev fieldQuotModOfPrime {p : EisensteinInt} (hp : Prime p) : Field (QuotMod p) :=
  letI : (Ideal.span ({p} : Set EisensteinInt)).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hp.irreducible
  Ideal.Quotient.field (Ideal.span ({p} : Set EisensteinInt))

/-- Every nonzero difference of two distinct units in `units6` has norm `1`, `3`, or `4`. -/
lemma normNat_sub_units6 {u v : EisensteinInt} (hu : u ∈ units6) (hv : v ∈ units6) (huv : u ≠ v) :
    normNat (u - v) = 1 ∨ normNat (u - v) = 3 ∨ normNat (u - v) = 4 := by
  simp only [units6, mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact (huv rfl).elim
    | decide

/-- For a good prime `p`, `normNat p ∉ {1, 3, 4}`. -/
lemma IsGoodPrime.normNat_ne_small {p : EisensteinInt} (hp : IsGoodPrime p) :
    normNat p ≠ 1 ∧ normNat p ≠ 3 ∧ normNat p ≠ 4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h1; exact hp.2.1.not_unit (isUnit_iff_normNat_eq_one.mpr h1)
  · intro h3
    have hdiv3 : 3 ∣ normNat p := by omega
    have hnl := hp.not_lam_dvd
    rw [not_lam_dvd_iff_norm_not_dvd_three] at hnl
    exact hnl hdiv3
  · intro h4
    have hp4 : p ∣ (4 : EisensteinInt) := by
      refine ⟨conj p, ?_⟩
      rw [mul_conj, ← normNat_coe_int, h4]; rfl
    have h4eq : (4 : EisensteinInt) = 2 * 2 := by ring
    rw [h4eq] at hp4
    have hp2 : p ∣ (2 : EisensteinInt) := (hp.2.1.dvd_or_dvd hp4).elim id id
    rcases hp2 with ⟨k, hk⟩
    have hkN : normNat k = 1 := by
      have hN := congrArg normNat hk
      rw [normNat_mul, h4] at hN
      have h2N : normNat (2 : EisensteinInt) = 4 := by decide
      rw [h2N] at hN
      omega
    exact hp.2.2 ⟨conj k, by
      rw [hk, mul_assoc, mul_conj, ← normNat_coe_int, hkN]; simp⟩

/-- Distinct elements of `units6` remain distinct modulo a good prime `p`. -/
lemma mkMod_injOn_units6 {p : EisensteinInt} (hp : IsGoodPrime p) :
    Set.InjOn (mkMod p) (units6 : Set EisensteinInt) := by
  intro u hu v hv heq
  by_contra huv
  rw [Finset.mem_coe] at hu hv
  have hdvd : p ∣ (u - v) := mkMod_eq_iff.mp heq
  rcases hdvd with ⟨k, hk⟩
  have hmul : normNat p * normNat k = normNat (u - v) := by rw [← normNat_mul, ← hk]
  have hne := hp.normNat_ne_small
  have h2le : 2 ≤ normNat p := by
    have hpos := normNat_pos hp.ne_zero
    omega
  have hkpos : 1 ≤ normNat k := by
    have hk0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact huv (sub_eq_zero.mp hk)
    exact normNat_pos hk0
  rcases normNat_sub_units6 hu hv huv with h | h | h
  · nlinarith
  · have : normNat k = 1 := by nlinarith
    have : normNat p = 3 := by nlinarith
    exact hne.2.1 this
  · -- normNat p * normNat k = 4 with normNat p ≥ 2 and ≠ 4 => normNat p = 2, impossible in ℤ[ω]!
    have h2 : normNat p = 2 := by
      rw [h] at hmul
      have hk2 : normNat k ≤ 2 := by nlinarith
      interval_cases normNat k <;> omega
    have hZ : normZ p = 2 := by rw [← normNat_coe_int, h2]; rfl
    have h4a := four_mul_normZ' p
    have h4b := four_mul_normZ p
    have ha : -1 ≤ p.a ∧ p.a ≤ 1 := by constructor <;> nlinarith [sq_nonneg (2 * p.b - p.a)]
    have hb : -1 ≤ p.b ∧ p.b ≤ 1 := by constructor <;> nlinarith [sq_nonneg (2 * p.a - p.b)]
    have ha' : p.a = -1 ∨ p.a = 0 ∨ p.a = 1 := by omega
    have hb' : p.b = -1 ∨ p.b = 0 ∨ p.b = 1 := by omega
    rcases ha' with ha' | ha' | ha' <;> rcases hb' with hb' | hb' | hb' <;>
      (unfold normZ at hZ; rw [ha', hb'] at hZ; norm_num at hZ)

/-- For a good prime `p`, `6 ∣ (normNat p - 1)`. -/
theorem six_dvd_normNat_sub_one {p : EisensteinInt} (hp : IsGoodPrime p) :
    6 ∣ (normNat p - 1) := by
  letI : Field (QuotMod p) := fieldQuotModOfPrime hp.2.1
  letI : Fintype (QuotMod p) := @Fintype.ofFinite _ (finite_quotMod hp.ne_zero)
  have hcard : Fintype.card (QuotMod p) = normNat p := by
    rw [← Nat.card_eq_fintype_card, natCard_quotMod_eq_normNat hp.ne_zero]
  have hcard_units : Fintype.card (QuotMod p)ˣ = normNat p - 1 := by
    rw [Fintype.card_units, hcard]
  -- Image of units6 in (QuotMod p)ˣ is a subgroup of order 6 (generated by mkMod p (-omega)).
  have hne0 : mkMod p (-omega) ≠ 0 := by
    intro h
    have hdvd : p ∣ -omega := mkMod_eq_zero_iff.mp h
    exact hp.2.1.not_unit (isUnit_of_dvd_unit hdvd (mem_units6_iff.mp (by simp [units6])))
  let g : (QuotMod p)ˣ := Units.mk0 (mkMod p (-omega)) hne0
  have hg6 : g ^ 6 = 1 := by
    ext
    change (mkMod p (-omega)) ^ 6 = 1
    rw [← map_pow]
    have h6 : (-omega) ^ 6 = 1 := by
      calc (-omega) ^ 6 = ((-omega) ^ 3) ^ 2 := by ring
        _ = (-(omega ^ 3)) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [omega_cube]
        _ = 1 := by ring
    rw [h6, map_one]
  have hord : orderOf g = 6 := by
    have hdvd6 : orderOf g ∣ 6 := orderOf_dvd_of_pow_eq_one hg6
    have hne1 : g ^ 1 ≠ 1 := by
      intro h; have h1 : mkMod p (-omega) = mkMod p 1 := by simpa [g] using congrArg Units.val h
      have := mkMod_injOn_units6 hp (by simp [units6]) (by simp [units6]) h1
      exact (by decide : -omega ≠ 1) this
    have hne2 : g ^ 2 ≠ 1 := by
      intro h
      have h1 : mkMod p (omega ^ 2) = mkMod p 1 := by
        have hv : (mkMod p (-omega)) ^ 2 = 1 := by simpa [g] using congrArg Units.val h
        rw [← map_pow, neg_sq] at hv; exact hv
      have := mkMod_injOn_units6 hp (by simp [units6]) (by simp [units6]) h1
      exact (by decide : omega ^ 2 ≠ 1) this
    have hne3 : g ^ 3 ≠ 1 := by
      intro h
      have h1 : mkMod p (-1) = mkMod p 1 := by
        have hv : (mkMod p (-omega)) ^ 3 = 1 := by simpa [g] using congrArg Units.val h
        rw [← map_pow] at hv
        have h3 : (-omega) ^ 3 = -1 := by
          calc (-omega) ^ 3 = -(omega ^ 3) := by ring
            _ = -1 := by rw [omega_cube]
        rw [h3] at hv
        exact hv
      have := mkMod_injOn_units6 hp (by simp [units6]) (by simp [units6]) h1
      exact (by decide : (-1 : EisensteinInt) ≠ 1) this
    have hpos : 0 < orderOf g := orderOf_pos g
    have hle6 : orderOf g ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd6
    interval_cases h : orderOf g
    · exact (hne1 (by rw [← h]; exact pow_orderOf_eq_one g)).elim
    · exact (hne2 (by rw [← h]; exact pow_orderOf_eq_one g)).elim
    · exact (hne3 (by rw [← h]; exact pow_orderOf_eq_one g)).elim
    · omega
    · omega
    · rfl
  rw [← hcard_units, ← hord]
  exact orderOf_dvd_card

/-- For a good prime `p` and `u` with `p ∤ u`, there is a unique `ζ ∈ units6` such that
`mkMod p ζ = (mkMod p u) ^ ((normNat p - 1) / 6)`. -/
theorem existsUnique_sextic_root {p : EisensteinInt} (hp : IsGoodPrime p)
    {u : EisensteinInt} (hu : ¬ p ∣ u) :
    ∃! ζ : EisensteinInt, ζ ∈ units6 ∧ mkMod p ζ = (mkMod p u) ^ ((normNat p - 1) / 6) := by
  letI : Field (QuotMod p) := fieldQuotModOfPrime hp.2.1
  letI : Fintype (QuotMod p) := @Fintype.ofFinite _ (finite_quotMod hp.ne_zero)
  have hcard : Fintype.card (QuotMod p) = normNat p := by
    rw [← Nat.card_eq_fintype_card, natCard_quotMod_eq_normNat hp.ne_zero]
  set x : QuotMod p := (mkMod p u) ^ ((normNat p - 1) / 6)
  have hx6 : x ^ 6 = 1 := by
    dsimp only [x]
    rw [← pow_mul]
    have hmul : (normNat p - 1) / 6 * 6 = normNat p - 1 :=
      Nat.div_mul_cancel (six_dvd_normNat_sub_one hp)
    rw [hmul]
    have hu0 : mkMod p u ≠ 0 := mt mkMod_eq_zero_iff.mp hu
    have hferm := FiniteField.pow_card_sub_one_eq_one (mkMod p u) hu0
    rwa [hcard] at hferm
  -- The 6 elements of units6.image (mkMod p) are all roots of X^6 - 1 in QuotMod p.
  -- Since X^6 - 1 has at most 6 roots in a field, x must lie in units6.image (mkMod p).
  let img := units6.image (mkMod p)
  have hcard_img : img.card = 6 := by
    rw [Finset.card_image_of_injOn (mkMod_injOn_units6 hp), card_units6]
  have hroots : ∀ y ∈ img, y ^ 6 = 1 := by
    intro y hy
    rcases mem_image.mp hy with ⟨ζ, hζ, rfl⟩
    rw [← map_pow]
    simp only [units6, mem_insert, mem_singleton] at hζ
    have hζ6 : ζ ^ 6 = 1 := by
      rcases hζ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hζ6, map_one]
  have hx_mem : x ∈ img := by
    by_contra hnx
    -- Then insert x img has 7 distinct roots of X^6 - 1, impossible!
    let P : Polynomial (QuotMod p) := Polynomial.X ^ 6 - 1
    have hP0 : P ≠ 0 := by
      intro h
      have hc := congrArg (fun q => q.coeff 6) h
      simp [P, Polynomial.coeff_one] at hc
    have hdeg : P.natDegree ≤ 6 := by
      calc (Polynomial.X ^ 6 - (1 : Polynomial (QuotMod p))).natDegree
          ≤ max (Polynomial.X ^ 6 : Polynomial (QuotMod p)).natDegree (1 : Polynomial (QuotMod p)).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ ≤ 6 := by simp
    have hsub : insert x img ⊆ P.roots.toFinset := by
      intro y hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
        sub_eq_zero]
      rcases mem_insert.mp hy with rfl | hy'
      · exact hx6
      · exact hroots y hy'
    have hcard7 : 7 ≤ (insert x img).card := by
      rw [Finset.card_insert_of_notMem hnx, hcard_img]
    have hle6 : (insert x img).card ≤ 6 :=
      (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' P).trans hdeg))
    omega
  rcases mem_image.mp hx_mem with ⟨ζ, hζ, hζeq⟩
  refine ⟨ζ, ⟨hζ, hζeq⟩, ?_⟩
  rintro ζ' ⟨hζ', hζ'eq⟩
  exact mkMod_injOn_units6 hp hζ' hζ (hζ'eq.trans hζeq.symm)

/-- The sextic residue symbol `(u / p)_6 ∈ ℂ` for a good prime `p`.
Takes values in the 6th roots of unity when `p ∤ u`, and `0` when `p ∣ u`. -/
def sexticSym (u p : EisensteinInt) : ℂ :=
  if hp : IsGoodPrime p then
    if hu : ¬ p ∣ u then toComplex (existsUnique_sextic_root hp hu).choose else 0
  else 0

lemma sexticSym_eq_zero_of_dvd {u p : EisensteinInt} (h : p ∣ u) : sexticSym u p = 0 := by
  simp [sexticSym, h]

lemma sexticSym_congr {u v p : EisensteinInt} (hp : IsGoodPrime p) (h : p ∣ (u - v)) :
    sexticSym u p = sexticSym v p := by
  have heq : mkMod p u = mkMod p v := mkMod_eq_iff.mpr h
  by_cases hu : p ∣ u
  · have hv : p ∣ v := mkMod_eq_zero_iff.mp (heq.symm.trans (mkMod_eq_zero_iff.mpr hu))
    rw [sexticSym_eq_zero_of_dvd hu, sexticSym_eq_zero_of_dvd hv]
  · have hv : ¬ p ∣ v := fun hv => hu (mkMod_eq_zero_iff.mp (heq.trans (mkMod_eq_zero_iff.mpr hv)))
    simp only [sexticSym, dif_pos hp, dif_pos hu, dif_pos hv]
    congr 1
    have h1 := (existsUnique_sextic_root hp hu).choose_spec.1
    exact ((existsUnique_sextic_root hp hv).choose_spec.2 _ ⟨h1.1, by rw [← heq]; exact h1.2⟩)

lemma sexticSym_one {p : EisensteinInt} (hp : IsGoodPrime p) : sexticSym 1 p = 1 := by
  have h1 : ¬ p ∣ 1 := fun h => hp.2.1.not_unit (isUnit_of_dvd_one h)
  simp only [sexticSym, dif_pos hp, dif_pos h1]
  have huniq := (existsUnique_sextic_root hp h1).choose_spec.2 1 ⟨by simp [units6], by simp⟩
  rw [← huniq, map_one]

lemma sexticSym_mul {u v p : EisensteinInt} (hp : IsGoodPrime p) :
    sexticSym (u * v) p = sexticSym u p * sexticSym v p := by
  by_cases hu : p ∣ u
  · rw [sexticSym_eq_zero_of_dvd (dvd_mul_of_dvd_left hu v), sexticSym_eq_zero_of_dvd hu, zero_mul]
  · by_cases hv : p ∣ v
    · rw [sexticSym_eq_zero_of_dvd (dvd_mul_of_dvd_right hv u), sexticSym_eq_zero_of_dvd hv, mul_zero]
    · have huv : ¬ p ∣ (u * v) := fun h => (hp.2.1.dvd_or_dvd h).elim hu hv
      simp only [sexticSym, dif_pos hp, dif_pos hu, dif_pos hv, dif_pos huv, ← map_mul]
      congr 1
      have hspec_u := (existsUnique_sextic_root hp hu).choose_spec.1
      have hspec_v := (existsUnique_sextic_root hp hv).choose_spec.1
      have hmul_unit : (existsUnique_sextic_root hp hu).choose *
          (existsUnique_sextic_root hp hv).choose ∈ units6 :=
        mem_units6_iff.mpr ((mem_units6_iff.mp hspec_u.1).mul (mem_units6_iff.mp hspec_v.1))
      have hmul_eq : mkMod p ((existsUnique_sextic_root hp hu).choose *
          (existsUnique_sextic_root hp hv).choose) =
          (mkMod p (u * v)) ^ ((normNat p - 1) / 6) := by
        rw [map_mul, hspec_u.2, hspec_v.2, map_mul, mul_pow]
      exact ((existsUnique_sextic_root hp huv).choose_spec.2 _ ⟨hmul_unit, hmul_eq⟩).symm

lemma norm_sexticSym_of_not_dvd {u p : EisensteinInt} (hp : IsGoodPrime p) (hu : ¬ p ∣ u) :
    ‖sexticSym u p‖ = 1 := by
  simp only [sexticSym, dif_pos hp, dif_pos hu, norm_toComplex]
  have hunit := mem_units6_iff.mp (existsUnique_sextic_root hp hu).choose_spec.1.1
  rw [isUnit_iff_normNat_eq_one.mp hunit]
  simp

lemma norm_sexticSym_le_one (u p : EisensteinInt) : ‖sexticSym u p‖ ≤ 1 := by
  by_cases hp : IsGoodPrime p
  · by_cases hu : p ∣ u
    · rw [sexticSym_eq_zero_of_dvd hu]; simp
    · rw [norm_sexticSym_of_not_dvd hp hu]
  · simp [sexticSym, hp]

lemma sexticSym_pow_six {u p : EisensteinInt} (hp : IsGoodPrime p) (hu : ¬ p ∣ u) :
    (sexticSym u p) ^ 6 = 1 := by
  simp only [sexticSym, dif_pos hp, dif_pos hu, ← map_pow]
  have h6 : ∀ z ∈ units6, z ^ 6 = 1 := by
    intro z hz
    simp only [units6, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hmem := (existsUnique_sextic_root hp hu).choose_spec.1.1
  calc toComplex ((existsUnique_sextic_root hp hu).choose ^ 6)
      = toComplex 1 := by rw [h6 _ hmem]
    _ = 1 := map_one _

/-- Valuation of a nonzero `n` at a primary prime `p`. -/
def primeExp (p n : EisensteinInt) : ℕ :=
  (UniqueFactorizationMonoid.normalizedFactors n).count (normalize p)

/-- The sextic character `χ_n(u) = (u / n)_6` extended multiplicatively to primary `n`
coprime to `6`. For `n = 1`, `chi 1 u = 1` for every `u` (including `u = 0`). -/
def chi (n u : EisensteinInt) : ℂ :=
  ∏ p ∈ primaryPrimesOf n, (sexticSym u p) ^ (primeExp p n)

/-- The cubic residue symbol `(u / n)_3 = χ_n(u)²`. -/
def cubicSym (n u : EisensteinInt) : ℂ := (chi n u) ^ 2

/-- The quadratic residue symbol `(u / n)_2 = χ_n(u)³`. -/
def quadSym (n u : EisensteinInt) : ℂ := (chi n u) ^ 3

lemma chi_one (u : EisensteinInt) : chi 1 u = 1 := by
  unfold chi
  have h : primaryPrimesOf 1 = ∅ := by
    ext p
    simp only [mem_primaryPrimesOf_iff isPrimary_one, notMem_empty, iff_false]
    rintro ⟨_, hp, hd⟩
    exact hp.not_unit (isUnit_of_dvd_one hd)
  rw [h, Finset.prod_empty]

lemma chi_prime {p : EisensteinInt} (hp : IsGoodPrime p) (u : EisensteinInt) :
    chi p u = sexticSym u p := by
  unfold chi primeExp
  have hnf : UniqueFactorizationMonoid.normalizedFactors p = {normalize p} :=
    UniqueFactorizationMonoid.normalizedFactors_irreducible hp.2.1.irreducible
  have hpp : primaryPrimesOf p = {p} := by
    ext q
    simp only [mem_primaryPrimesOf_iff hp.1, mem_singleton]
    constructor
    · rintro ⟨hq_prim, hq_prime, hq_dvd⟩
      rcases hp.2.1.irreducible.isUnit_or_isUnit (show p = q * _ from hq_dvd.choose_spec) with hu | hu
      · exact (hq_prime.not_unit hu).elim
      · rcases hu with ⟨v, hv⟩
        have hass : Associated q p := ⟨v, by rw [hv]; exact hq_dvd.choose_spec.symm⟩
        have heq := primaryGen_eq_of_associated hq_prim.not_lam_dvd hass
        rwa [primaryGen_eq_self hq_prim, primaryGen_eq_self hp.1] at heq
    · rintro rfl; exact ⟨hp.1, hp.2.1, dvd_rfl⟩
  rw [hpp, hnf]
  simp

lemma chi_mul_right {n : EisensteinInt} (hn : IsPrimary n) (h2 : ¬ (2 : EisensteinInt) ∣ n)
    (u v : EisensteinInt) : chi n (u * v) = chi n u * chi n v := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  obtain ⟨hp_prim, hp_prime, hp_dvd⟩ := (mem_primaryPrimesOf_iff hn).mp hp
  have hp_good : IsGoodPrime p := ⟨hp_prim, hp_prime, fun h2p => h2 (h2p.trans hp_dvd)⟩
  rw [sexticSym_mul hp_good, mul_pow]

lemma norm_chi_le_one (n u : EisensteinInt) : ‖chi n u‖ ≤ 1 := by
  unfold chi
  rw [norm_prod]
  exact Finset.prod_le_one (fun _ _ => by positivity) fun p _ => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_sexticSym_le_one u p)

/-! ### Ray class groups and finite-order Hecke characters over `K = ℚ(√-3)` -/

/-- A ray class character modulo `m`: a multiplicative character on `(𝒪 / (m))ˣ` trivial on
the six units `units6`, extended by zero to `𝒪`. -/
structure RayClassChar (m : EisensteinInt) where
  toMulChar : MulChar (QuotMod m) ℂ
  unit_trivial : ∀ u ∈ units6, toMulChar (mkMod m u) = 1

namespace RayClassChar

/-- Evaluate a ray class character on `n ∈ 𝒪` (zero if not coprime to `m`). -/
def eval {m : EisensteinInt} (ξ : RayClassChar m) (n : EisensteinInt) : ℂ :=
  ξ.toMulChar (mkMod m n)

lemma eval_mul {m : EisensteinInt} (ξ : RayClassChar m) (a b : EisensteinInt) :
    ξ.eval (a * b) = ξ.eval a * ξ.eval b := by
  simp [eval, map_mul]

lemma eval_one {m : EisensteinInt} (ξ : RayClassChar m) : ξ.eval 1 = 1 := by
  simp [eval, map_one]

lemma eval_unit {m : EisensteinInt} (ξ : RayClassChar m) {u : EisensteinInt} (hu : IsUnit u) :
    ξ.eval u = 1 :=
  ξ.unit_trivial u (mem_units6_iff.mpr hu)

lemma eval_associated {m : EisensteinInt} (ξ : RayClassChar m) {a b : EisensteinInt}
    (h : Associated a b) : ξ.eval a = ξ.eval b := by
  rcases h with ⟨u, rfl⟩
  rw [eval_mul, ξ.eval_unit u.isUnit, mul_one]

end RayClassChar

end EisensteinInt
end QuasiRiemannHypothesis
