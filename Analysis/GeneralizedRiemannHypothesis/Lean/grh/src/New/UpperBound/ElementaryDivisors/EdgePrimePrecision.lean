import New.UpperBound.ElementaryDivisors.ElementaryDivisorTheorem

/-! At the original even Frobenius cycle, the edge congruence has
integer prime-power precision. The next division step keeps the
same scalar payment and defect space. -/

noncomputable section

namespace New.FrobeniusCycle

open Finset IsLocalRing

set_option autoImplicit false
set_option maxHeartbeats 470000

variable {N k : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O]

variable (T : FrobeniusCycle N W O)

/-- The original edge congruence's precision in powers of the prime. -/
def edgePrimePrecision (k : ℕ) : ℕ := T.congruencePrecision k / 2

private theorem edge_precision_integer_arithmetic (hk : 2 ≤ k) :
    let h := T.edgePrimePrecision k
    T.congruencePrecision k = 2*h ∧ 2*(N*T.multinomialExponent k)+1 ≤ h-1 := by
  classical
  intro h
  let ℓ := #{s : ZMod N | T.isEven s}
  let v := ℓ * T.multinomialExponent k
  have split : ℓ + ℓ = N := T.card_isEven_add_self
  have nonzero : 0 < N := NeZero.pos N
  have half : 0 < ℓ := by omega
  have fLive : 0 < T.frobExp := Nat.pos_of_ne_zero fun zero => by simpa [zero] using T.five_le_P
  have c₀ : 2 ≤ T.multinomialExponent k := by
    have square : 2 ≤ k^2 := hk.trans (Nat.le_self_pow two_ne_zero k)
    exact square.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos fLive nonzero))
  have vLive : 2 ≤ v := c₀.trans (Nat.le_mul_of_pos_left _ half)
  have tEq : N * T.multinomialExponent k = 2 * v := by
    calc
      _ = (ℓ + ℓ) * T.multinomialExponent k := congrArg (· * T.multinomialExponent k) split.symm
      _ = _ := by dsimp only [v]; ring
  have cEq : T.congruencePrecision k = 5 * (2*v) := by
    rw [congruencePrecision, tEq]
  have hEq : h = 5*v := by unfold h edgePrimePrecision; omega
  omega

/-- The literal modulus in the original near-inverse congruence and
edge conditions is exactly an integer power of the prime. -/
theorem edge_precision_eq_prime_power (hk : 2 ≤ k) :
    T.sqrtPrime ^ T.congruencePrecision k = (T.p : O) ^ T.edgePrimePrecision k := by
  rw [(T.edge_precision_integer_arithmetic hk).1, pow_mul, T.sqrtPrime_sq]

/-- The original one-less precision differs from the lower integer
power by exactly one factor of the source square root. -/
theorem edge_precision_predecessor_eq (hk : 2 ≤ k) :
    T.sqrtPrime ^ (T.congruencePrecision k - 1) =
      T.sqrtPrime * (T.p : O) ^ (T.edgePrimePrecision k - 1) := by
  have bound := T.edge_precision_integer_arithmetic hk
  have h : T.congruencePrecision k - 1 = 2 * (T.edgePrimePrecision k - 1) + 1 := by omega
  rw [h, pow_succ', pow_mul, T.sqrtPrime_sq]

/-- At the lower integer precision, the same payment times the prime
still divides the modulus, as required in the one-step saturation. -/
theorem edge_prime_precision_payment_dvd (hk : 2 ≤ k) :
    (T.p : O) ^ (2 * (N * T.multinomialExponent k)) * (T.p : O) ∣
      (T.p : O) ^ (T.edgePrimePrecision k - 1) := by
  rw [← pow_succ]
  exact pow_dvd_pow _ (T.edge_precision_integer_arithmetic hk).2

/-- The original small defect space bounds reductions at the lower
integer precision, with the same submodule of admissible forms. -/
theorem IsEdgeCondition.residue_mem_at_prime_precision [IsDomain O] [ValuationRing O]
    {n r : ℕ} {θ : ℝ} {b : Exponents N k n → O}
    {C : Submodule O (Exponents N k n → O)}
    {S : Submodule (ResidueField O) (Exponents N k n → ResidueField O)}
    {Av : Matrix (Exponents N k n) (Exponents N k n) O}
    (condition : T.IsEdgeCondition r (T.congruencePrecision k) θ b C S Av)
    (hk : 2 ≤ k) (x : Exponents N k n → O)
    (hx : ((T.p : O) ^ (T.edgePrimePrecision k - 1)) • x ∈ C) :
    (fun β : Exponents N k n => residue O (x β)) ∈ S := by
  apply condition.residue_mem
  rw [T.edge_precision_predecessor_eq hk, mul_smul]
  exact C.smul_mem _ hx

end New.FrobeniusCycle

end
