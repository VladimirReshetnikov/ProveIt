import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedUnsmoothing
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-!
# From the individual character bounds to the original gcd comparator

Index the comparator product by the prime-power integers. Each such
integer contributes exactly one factor with prime base given by its
least prime factor. Orthogonality over all divisor moduli reads the
same weight, including the principal term at modulus one.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedCharacterTransfer

open ArithmeticFunction
open scoped BigOperators

/-- The original gcd product, indexed by distinct prime-power integers. -/
def comparator (m y : ℕ) : ℕ :=
  ∏ a ∈ (Finset.range (y+1)).filter IsPrimePow, a.minFac ^ m.gcd (a-1)

/-- The original prime and positive exponent pairs at the cutoff. -/
def primePowerIndices (y : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (y+1)).product (Finset.range (y+1))).filter
    (fun pk => pk.1.Prime ∧ 0 < pk.2 ∧ pk.1 ^ pk.2 ≤ y)

/-- Membership in the prime and positive exponent table at a given cutoff. -/
theorem mem_primePowerIndices {y : ℕ} {pk : ℕ × ℕ} :
    pk ∈ primePowerIndices y ↔ pk.1 ≤ y ∧ pk.2 ≤ y ∧ pk.1.Prime ∧ 0 < pk.2 ∧ pk.1 ^ pk.2 ≤ y := by
  rcases pk with ⟨p,k⟩
  simp only [primePowerIndices, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
  tauto

/-- Reindex a product of prime-power weights by the prime and positive exponent. -/
@[to_additive sum_primePowers /-- Reindex a sum of prime-power weights by the prime and positive exponent. -/]
theorem prod_primePowers {M : Type*} [CommMonoid M] (y : ℕ) (w : ℕ → ℕ → M) :
    (∏ pk ∈ primePowerIndices y, w pk.1 (pk.1 ^ pk.2)) =
      ∏ a ∈ (Finset.range (y+1)).filter IsPrimePow, w a.minFac a := by
  classical
  refine Finset.prod_bij (fun pk _ => pk.1 ^ pk.2) ?_ ?_ ?_ ?_
  · intro pk hp
    obtain ⟨_,_,prime,hk,hy⟩ := mem_primePowerIndices.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hy),
      (isPrimePow_nat_iff _).2 ⟨_,_,prime,hk,rfl⟩⟩
  · intro pk hp uv huv he
    obtain ⟨_,_,pp,hk,_⟩ := mem_primePowerIndices.mp hp
    obtain ⟨_,_,pu,hv,_⟩ := mem_primePowerIndices.mp huv
    have ep : pk.1 = uv.1 := by
      simpa only [pp.pow_minFac hk.ne', pu.pow_minFac hv.ne'] using congrArg Nat.minFac he
    exact Prod.ext ep (Nat.pow_right_injective pp.two_le (by rwa [← ep] at he))
  · intro a ha
    obtain ⟨hav, hyp⟩ := Finset.mem_filter.mp ha
    have hay := Nat.le_of_lt_succ (Finset.mem_range.mp hav)
    obtain ⟨p,hp,k,hk,pp,hpositive,hpow⟩ := (isPrimePow_nat_iff_bounded a).1 hyp
    exact ⟨(p,k), mem_primePowerIndices.mpr
      ⟨hp.trans hay, hk.trans hay, pp, hpositive, hpow ▸ hay⟩, hpow⟩
  · intro pk hp
    obtain ⟨_,_,prime,hk,_⟩ := mem_primePowerIndices.mp hp
    rw [prime.pow_minFac hk.ne']

/-- Reindex the source prime-power product without duplicating any factors. -/
theorem comparator_eq_primePowerProduct (m y : ℕ) :
    comparator m y = ∏ pk ∈ primePowerIndices y, pk.1 ^ m.gcd (pk.1 ^ pk.2-1) :=
  (prod_primePowers y fun p a => p ^ m.gcd (a-1)).symm

/-- The von Mangoldt step at an integral cutoff. -/
noncomputable def primePowerSum {q : ℕ} (χ : DirichletCharacter ℂ q) (y : ℕ) : ℂ :=
  ∑ a ∈ Finset.range (y+1), χ (a : ZMod q) * (vonMangoldt a : ℂ)

/-- This is the unsmoothed step used by the contour proof. -/
theorem primePowerSum_eq_step {q : ℕ} (χ : DirichletCharacter ℂ q) (y Y : ℕ) (hy : y ≤ Y) :
    primePowerSum χ y = OneSidedPrimeAverage.finitePrimePowerStep χ Y (y : ℝ) :=
  (OneSidedUnsmoothing.finitePrimePowerStep_cutoff χ hy).symm

/-- A positive integer is one in the residue ring exactly when its predecessor is divisible. -/
theorem cast_eq_one_iff_dvd (a q : ℕ) (ha : 1 ≤ a) :
    (a : ZMod q) = 1 ↔ q ∣ a-1 := by
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  exact ⟨fun h => (Nat.modEq_iff_dvd' ha).1 h.symm, fun h => ((Nat.modEq_iff_dvd' ha).2 h).symm⟩

/-- Orthogonality at each divisor modulus and the totient divisor sum give
the original gcd weight. -/
theorem sum_character_values (m a : ℕ) (hm : 0 < m) (ha : 1 ≤ a) :
    ∑ q ∈ m.divisors, ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q) = (m.gcd (a-1) : ℂ) := by
  classical
  calc
    _ = ∑ q ∈ m.divisors, if q ∣ a-1 then (q.totient : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      letI : NeZero q := ⟨(Nat.pos_of_mem_divisors hq).ne'⟩
      simp only [DirichletCharacter.sum_characters_eq, cast_eq_one_iff_dvd a q ha]
    _ = ∑ q ∈ (m.gcd (a-1)).divisors, (q.totient : ℂ) := by
      rw [← Finset.sum_filter]
      congr 1
      ext q
      have hg : (m.gcd (a-1)) ≠ 0 := (Nat.gcd_pos_of_pos_left _ hm).ne'
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      exact ⟨fun ⟨⟨h₁,_⟩,h₂⟩ => ⟨⟨h₁,h₂⟩,hg⟩, fun ⟨⟨h₁,h₂⟩,_⟩ => ⟨⟨h₁,hm.ne'⟩,h₂⟩⟩
    _ = _ := by exact_mod_cast Nat.sum_totient (m.gcd (a-1))

/-- The comparator is positive even at an empty cutoff. -/
theorem comparator_positive (m y : ℕ) : 0 < comparator m y := by
  apply Finset.prod_pos
  intro a ha
  exact pow_pos (Nat.minFac_pos a) _

/-- The exact logarithm of the original gcd comparator is the sum of
the prime-power steps over every character of every divisor modulus. -/
theorem log_comparator_eq_sum (m y : ℕ) (hm : 0 < m) :
    (Real.log (comparator m y : ℝ) : ℂ) =
      ∑ q ∈ m.divisors, ∑ χ : DirichletCharacter ℂ q, primePowerSum χ y := by
  classical
  have fac (a : ℕ) : ((a.minFac : ℝ) ^ m.gcd (a-1)) ≠ 0 := by
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.minFac_pos a).ne')
  unfold comparator primePowerSum
  push_cast
  rw [Real.log_prod (fun a _ => fac a)]
  simp only [Real.log_pow, Complex.ofReal_sum, Complex.ofReal_mul]
  conv_rhs =>
    arg 2
    intro q
    rw [Finset.sum_comm]
  rw [Finset.sum_comm, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [← Finset.sum_mul, Complex.ofReal_natCast]
  by_cases hp : IsPrimePow a
  · rw [if_pos hp, sum_character_values m a hm hp.one_lt.le, vonMangoldt_apply, if_pos hp]
  · rw [if_neg hp, vonMangoldt_eq_zero_iff.mpr hp, Complex.ofReal_zero]
    simp

/-- The principal contribution in the report’s normalization. -/
noncomputable def principalCoefficient {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ := by
  classical
  exact if χ = 1 then 1 else 0

/-- The centered character hypothesis at the two original cutoffs. -/
def HasCharacterBounds (m n : ℕ) (C L : ℝ) : Prop :=
  ∀ q ∈ m.divisors, ∀ χ : DirichletCharacter ℂ q, ∀ y : ℕ, y = n ∨ y = 2*n →
    ‖primePowerSum χ y - principalCoefficient χ * (y : ℂ)‖ ≤ C * Real.sqrt y * L^2

/-- The principal terms cancel in the signed difference for an individual character. -/
theorem character_difference_le {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) (C L : ℝ)
    (h₁ : ‖primePowerSum χ n - principalCoefficient χ * (n : ℂ)‖ ≤ C * Real.sqrt n * L^2)
    (h₂ : ‖primePowerSum χ (2*n) - principalCoefficient χ * ((2*n : ℕ) : ℂ)‖ ≤
      C * Real.sqrt (2*n : ℕ) * L^2) :
    ‖primePowerSum χ (2*n) - 2*primePowerSum χ n‖ ≤ C*(2+Real.sqrt 2)*Real.sqrt n*L^2 := by
  have eq : primePowerSum χ (2*n) - 2*primePowerSum χ n =
      (primePowerSum χ (2*n) - principalCoefficient χ * ((2*n : ℕ) : ℂ)) -
          2*(primePowerSum χ n - principalCoefficient χ * (n : ℂ)) := by
    push_cast
    ring
  rw [eq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_ofNat]
  have hsqrt : Real.sqrt ((2*n : ℕ) : ℝ) = Real.sqrt 2 * Real.sqrt n := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsqrt] at h₂
  nlinarith only [h₁,h₂]

/-- The linear principal terms cancel before taking the absolute value.
The remaining fixed sum has exactly m character terms. -/
theorem log_comparator_difference_le (m n : ℕ) (C L : ℝ) (hm : 0 < m)
    (h : HasCharacterBounds m n C L) :
    |Real.log (comparator m (2*n) : ℝ) - 2*Real.log (comparator m n : ℝ)| ≤
      C*(2+Real.sqrt 2)*(m : ℝ)*Real.sqrt n*L^2 := by
  classical
  let r : ℝ := C*(2+Real.sqrt 2)*Real.sqrt n*L^2
  have point (q : ℕ) (hq : q ∈ m.divisors) (χ : DirichletCharacter ℂ q) :
      ‖primePowerSum χ (2*n) - 2*primePowerSum χ n‖ ≤ r :=
    character_difference_le χ n C L (h q hq χ n (Or.inl rfl)) (h q hq χ (2*n) (Or.inr rfl))
  have expand : ((Real.log (comparator m (2*n) : ℝ) - 2*Real.log (comparator m n : ℝ) : ℝ) : ℂ) =
      ∑ q ∈ m.divisors, ∑ χ : DirichletCharacter ℂ q, (primePowerSum χ (2*n) - 2*primePowerSum χ n) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [log_comparator_eq_sum _ _ hm, log_comparator_eq_sum _ _ hm]
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  change ‖Real.log (comparator m (2*n) : ℝ) - 2*Real.log (comparator m n : ℝ)‖ ≤ _
  rw [← Complex.norm_real, expand]
  calc
    _ ≤ ∑ q ∈ m.divisors, ∑ χ : DirichletCharacter ℂ q, r := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => point q hq χ)
    _ = ∑ q ∈ m.divisors, (q.totient : ℝ)*r := by
      apply Finset.sum_congr rfl
      intro q hq
      letI : NeZero q := ⟨(Nat.pos_of_mem_divisors hq).ne'⟩
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_totient]
      unfold r
      ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedCharacterTransfer
