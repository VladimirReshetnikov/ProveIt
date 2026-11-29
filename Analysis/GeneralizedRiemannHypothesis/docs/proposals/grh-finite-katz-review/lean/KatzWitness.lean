import FiniteKatz
import NormEndpoint

/-! Combine exact formal-series endpoint maxima with the finite modular return.
    The concrete submultiplicativity input follows from an integral addition law. -/

namespace FiniteKatz
open PowerSeries

/-- Pure normalization of the endpoint. In the CM application,
    a = ‖ϖ‖ and b*a = p^(-1/(p-1)), so the remaining factorial
    input is the elementary Legendre identity at p-powers. -/
theorem factorial_endpoint_normalize {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {N : ℕ} (hN : 0 < N) :
    (b*a)^(N-1) * a / a^N = b⁻¹ * b^N := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  simp only [Nat.succ_sub_one, mul_pow, pow_succ, mul_assoc]
  rw [mul_div_cancel_right₀ _ (mul_ne_zero (pow_ne_zero _ ha.ne') ha.ne'),
    mul_left_comm, inv_mul_cancel₀ hb.ne', mul_one]

/-- For a sequence of maxima of formal-series monomial jets satisfying the
    formal-law product bound, the first column at each q-power implies a
    monomial witness at every order. Neither maxima nor witnesses are postulated
    at those q-powers: the endpoint is proved from integral rescaling. -/
theorem power_witness_of_row_bounds {R K : Type*} [CommRing R] [NormedField K]
    (ι : R →+* K) (bounded : ∀ u, ‖ι u‖ ≤ 1)
    (T : PowerSeries K) (Y : PowerSeries R) {t : K} (ht : t ≠ 0) (ht₁ : ‖t‖ ≤ 1)
    (rescaling : rescale t T = C t * map ι Y)
    {q : ℕ} (hq : 1 < q) {b : ℝ} (hb : 0 < b)
    (unit : ∀ j : ℕ, ‖ι (coeff (q^j) Y)‖ = 1)
    (factorials : ∀ j : ℕ, ‖((q^j).factorial : K)‖ = (b*‖t‖)^(q^j - 1))
    (c : ℕ → ℝ) (maximal : ∀ n, IsGreatest
      ((fun k : ℕ ↦ ‖(n.factorial : K) * coeff n (T^k)‖) '' Set.Icc 0 n) (c n))
    (c_nonneg : ∀ n, 0 ≤ c n) (c₀ : c 0 = 1)
    (product_bound : ∀ m n, c (m+n) ≤ c m*c n) (n : ℕ) :
    ∃ k ≤ n, b^n ≤ ‖(n.factorial : K) * coeff n (T^k)‖ := by
  have endpoints (j : ℕ) : c (q^j) = b⁻¹*b^(q^j) := by
    have hpos : 0 < q^j := pow_pos (by omega) _
    have hmax := norm_endpoint_isGreatest ι bounded T Y ht ht₁ rescaling hpos (unit j)
    rw [(maximal _).unique hmax, factorials]
    exact factorial_endpoint_normalize (norm_pos_iff.mpr ht) hb hpos
  have h := pow_le_of_submultiplicative hq c hb (inv_pos.mpr hb)
    c_nonneg c₀ product_bound endpoints n
  obtain ⟨k, hk, heq⟩ := (maximal n).1
  exact ⟨k, hk.2, h.trans_eq heq.symm⟩

end FiniteKatz

#print axioms FiniteKatz.factorial_endpoint_normalize
#print axioms FiniteKatz.power_witness_of_row_bounds
