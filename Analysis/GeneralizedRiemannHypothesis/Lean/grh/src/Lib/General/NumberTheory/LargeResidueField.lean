import Lib.General.NumberTheory.PadicLimitsValuation

/-!
# Coefficient rings with a large residue field

Every sufficiently large coefficient ring contains an integral primitive root of a prescribed order
prime to `ℓ`. Its residue has the same order, so the cardinality of the residue field exceeds any
fixed bound for all sufficiently large coefficient rings.

Notions from other files:
* `New.CoeffRing ℓ`: rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`, ordered
  by inclusion;
* `New.ThePrime ℓ`: the class saying that `ℓ` is prime.
-/

namespace New.Selmer

open IsDiscreteValuationRing IsLocalRing IntermediateField Module Polynomial

variable {ℓ : ℕ} [ThePrime ℓ]

/-- If a coefficient ring `O`, the ring of integers of a finite Galois extension of `ℚ_ℓ`, holds a
primitive `m`-th root of unity `ζ` of `ℚ̄_ℓ` and `m` is prime to `ℓ`, then the residue field of
`O` has at least `m` elements. -/
lemma le_card_residueField_of_isPrimitiveRoot {O : CoeffRing ℓ} {m : ℕ} (hm : ¬ℓ ∣ m) {ζ : ↑O}
    (hζ : IsPrimitiveRoot (ζ : PadicAlgCl ℓ) m) : m ≤ Nat.card (ResidueField O) := by
  -- The residue of `ζ` has order `m`: if `ζ ^ j ≠ 1`, then `ζ ^ j - 1` divides the unit `m`.
  have : Finite (ResidueField O) := Ring.HasFiniteQuotients.finiteQuotient (not_a_field O)
  have h_norm_m : ‖((m : ↑O) : PadicAlgCl ℓ)‖ = 1 := by
    push_cast
    rw [← map_natCast (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)), PadicAlgCl.norm_extends]
    exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hm)
  have hζ_pow : ζ ^ m = 1 := Subtype.ext hζ.pow_eq_one
  have h_prim : IsPrimitiveRoot (residue O ζ) m := by
    refine ⟨by rw [← map_pow, hζ_pow, map_one], fun j hj ↦ hζ.dvd_of_pow_eq_one j ?_⟩
    by_contra h_ne
    have h_dvd : ζ ^ j - 1 ∣ (m : ↑O) :=
      sub_one_dvd_natCast_of_pow_eq_one (by rw [pow_right_comm, hζ_pow, one_pow])
        fun h ↦ h_ne (congrArg Subtype.val h)
    have h_isUnit : IsUnit (ζ ^ j - 1) :=
      isUnit_of_dvd_unit h_dvd ((O.isUnit_iff_norm_eq_one _).2 h_norm_m)
    exact (h_isUnit.map (residue O)).ne_zero (by simp [hj])
  exact h_prim.eq_orderOf.le.trans orderOf_le_card

/-- A fixed prime-to-`ℓ` root of unity gives an eventual lower bound for the residue-field size. -/
theorem eventually_lt_card_residueField (ℓ : ℕ) [ThePrime ℓ] (c : ℕ) :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop, c < Nat.card (ResidueField O) := by
  have hp : ℓ.Prime := Fact.out
  let m := ℓ * (c + 1) + 1
  have : NeZero m := ⟨Nat.succ_ne_zero _⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl ℓ) m
  filter_upwards [CoeffRing.eventually_mem (hζ.isOfFinOrder (NeZero.ne _)).norm_eq_one.le] with O hO
  have hcop : ¬ℓ ∣ m := by simpa [m, Nat.dvd_add_right (dvd_mul_right ℓ (c+1))] using hp.not_dvd_one
  have hm : c < m := by dsimp [m]; nlinarith [hp.two_le]
  exact hm.trans_le (le_card_residueField_of_isPrimitiveRoot hcop (ζ := ⟨ζ, hO⟩) hζ)

end New.Selmer
