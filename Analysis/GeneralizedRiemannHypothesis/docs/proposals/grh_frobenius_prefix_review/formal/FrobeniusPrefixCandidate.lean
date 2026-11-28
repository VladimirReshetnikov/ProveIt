/-
Portions adapted from ProveIt, Analysis/GeneralizedRiemannHypothesis/Lean/grh,
revision 90cbcfd64f275b6e53d7bbf773391cbf0b127809, CupProductBound.lean.
Original portions copyright 2026 Anthropic, PBC, licensed under Apache-2.0.
See LICENSE.source.txt and NOTICE.source.txt in this directory.
Modified here into an uncompiled source-integration proposal.
-/

import New.Congruences.Lifting.CupProductBound

/-!
# Unramified cokernel bounds by height expansion and Frobenius

SOURCE-INTEGRATION CANDIDATE. This file has not been elaborated: no Lean executable or
matching project cache is available in the research environment. It contains no `sorry`
or added axioms, but that is not a claim of compilation or kernel verification.

The mathematical proof is supplied in ../sections/frobenius_prefix_theorem.tex.
The imports deliberately reuse the existing source; the candidate does not claim to remove
CupProductBound or its ramified branch from the dependency closure.
-/

noncomputable section

namespace New.Lift.KummerChart.PairingSide

open Period Ideal Finset

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {k : KummerChart Γ}
  {O : k.Coeffs} {S : k.PairingSide O}

/-- A height shift and Frobenius division, modulo `p^(κ+1)`.
The modulus absorbs the binomial terms with too few factors of `E`.
Unlike `p_pow_mul_z_pow_div_mem_liftIdeal`, this step keeps the p-exponent zero;
it pays for that by adding `κ` to the coordinate exponent before dividing by `p`. -/
lemma z_pow_div_mem_liftIdeal_unramified
    (hk : k.IsUnramified) {κ n w : ℕ} {i : k.Letter}
    (h_wt : ∀ u ∈ S.jumpSet (k.letterFrob i), u ≤ w)
    (h_mem : k.z.val ^ n ∈ S.liftIdeal (p ^ (κ + 1)) 0 (k.letterFrob i)) :
    k.z.val ^ ((n + w + κ) / p) ∈ S.liftIdeal (p ^ (κ + 1)) 0 i := by
  have h_rel : (1 : Ainf) * k.E + (-1 : Ainf) * p = k.z := by
    rw [hk.1]
    push_cast
    ring
  have h_up : k.z.val ^ (n + w + κ) ∈
      S.liftIdeal (p ^ (κ + 1)) 1 (k.letterFrob i) := by
    have h := mul_add_pow_mem_of_mul_pow_mem
      (u := (1 : Ainf)) (v := (-1 : Ainf))
      (mul_E_pow_mem_liftIdeal_one h_mem h_wt)
      (p_pow_mem_liftIdeal_self (S := S) (l := 1) (i := k.letterFrob i) (κ := κ + 1))
    simpa [h_rel, ← pow_add, Nat.add_assoc] using h
  simpa using mem_liftIdeal_zero_of_mem_liftIdeal_one_letterFrob
    (S := S) (r := p ^ (κ + 1)) (i := i) 0 0
    (Nat.mul_div_le (n + w + κ) p)
    (by simpa using h_up)
    (by rw [padicValNat_mul_div_factorial])

/-- Repeated height shifts along a finite Frobenius prefix.
The inequality is kept over naturals, avoiding real divisions and geometric limits. -/
lemma exists_z_pow_mem_liftIdeal_prefix_unramified
    (hk : k.IsUnramified) {κ A w J : ℕ}
    (h_start : ∀ j : k.Letter, k.z.val ^ A ∈ S.liftIdeal (p ^ (κ + 1)) 0 j)
    {i : k.Letter}
    (h_next : ∀ t ∈ Icc 1 J, ∀ u ∈ S.jumpSet ((k.letterFrob ^ t) i), u ≤ w) :
    ∃ n : ℕ, k.z.val ^ n ∈ S.liftIdeal (p ^ (κ + 1)) 0 i ∧
      (p - 1) * p ^ J * n ≤ (p - 1) * A + (w + κ) * (p ^ J - 1) := by
  induction J generalizing i with
  | zero => exact ⟨A, h_start i, by simp⟩
  | succ J ih =>
    have h_later : ∀ t ∈ Icc 1 J,
        ∀ u ∈ S.jumpSet ((k.letterFrob ^ t) (k.letterFrob i)), u ≤ w :=
      fun t ht ↦ h_next (t + 1) (by grind)
    have h_first : ∀ u ∈ S.jumpSet (k.letterFrob i), u ≤ w :=
      h_next 1 (by simp)
    obtain ⟨n, h_mem, h_bound⟩ := ih h_later
    refine ⟨(n + w + κ) / p,
      z_pow_div_mem_liftIdeal_unramified hk h_first h_mem, ?_⟩
    have hp_one : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    have hq_one : 1 ≤ p ^ J := by
      have := pow_pos (Fact.out : p.Prime).pos J
      omega
    have hq_mul : p ^ J ≤ p * p ^ J := Nat.le_mul_of_pos_left _ (by omega)
    have h_geom : (p ^ J - 1) + (p - 1) * p ^ J = p ^ (J + 1) - 1 := by
      rw [Nat.sub_mul, one_mul, pow_succ, Nat.mul_comm (p ^ J) p]
      omega
    calc
      (p - 1) * p ^ (J + 1) * ((n + w + κ) / p)
          = ((p - 1) * p ^ J) * (p * ((n + w + κ) / p)) := by
              rw [pow_succ]
              ring
      _ ≤ ((p - 1) * p ^ J) * (n + w + κ) :=
        Nat.mul_le_mul_left _ (Nat.mul_div_le (n + w + κ) p)
      _ = (p - 1) * p ^ J * n + (w + κ) * ((p - 1) * p ^ J) := by ring
      _ ≤ ((p - 1) * A + (w + κ) * (p ^ J - 1)) +
          (w + κ) * ((p - 1) * p ^ J) := Nat.add_le_add_right h_bound _
      _ = (p - 1) * A + (w + κ) * ((p ^ J - 1) + (p - 1) * p ^ J) := by ring
      _ = (p - 1) * A + (w + κ) * (p ^ (J + 1) - 1) := by rw [h_geom]

/-- A direct replacement for the unramified instance of
`killsCokernel_zero_of_jumps_le`.

The budget is written in subtraction-free form. For `p ≥ 3` it is equivalent to
`p*(ω+(p^J-1)*ω') ≤ (p^2-3*p+1)*κ*p^J` over the integers.
It keeps all factorial and integral-lattice arguments in the retained source. -/
lemma exists_z_pow_mem_liftIdeal_of_unramified_prefix_budget
    (hk : k.IsUnramified) {ω ω' J κ : ℕ} {i : k.Letter}
    (h_jumps : ∀ j : k.Letter, ∀ u ∈ S.jumpSet j, u ≤ ω)
    (h_next : ∀ t ∈ Icc 1 J, ∀ u ∈ S.jumpSet ((k.letterFrob ^ t) i), u ≤ ω')
    (h_budget : p * (ω + (p ^ J - 1) * ω' + κ * p ^ J) ≤
      (p - 1) ^ 2 * κ * p ^ J) :
    ∃ n : ℕ, k.z.val ^ n ∈ S.liftIdeal (p ^ (κ + 1)) 0 i ∧
      n + padicValNat p n.factorial ≤ κ := by
  obtain ⟨a, h_start, h_global⟩ := exists_z_pow_mem_liftIdeal h_jumps κ
  have h_global' : (p - 1) * a ≤ ω + κ := by
    simpa [hk.right.1] using h_global
  obtain ⟨n, h_mem, h_prefix⟩ :=
    exists_z_pow_mem_liftIdeal_prefix_unramified hk h_start h_next
  have hp_one : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp_pos : 0 < p - 1 := by omega
  have hq_one : 1 ≤ p ^ J := by
    have := pow_pos (Fact.out : p.Prime).pos J
    omega
  have hκq : κ * (p ^ J - 1) + κ = κ * p ^ J := by
    calc
      κ * (p ^ J - 1) + κ = κ * ((p ^ J - 1) + 1) := by ring
      _ = κ * p ^ J := by rw [Nat.sub_add_cancel hq_one]
  have h_n : (p - 1) * p ^ J * n ≤ ω + (p ^ J - 1) * ω' + κ * p ^ J := by
    calc
      _ ≤ (p - 1) * a + (ω' + κ) * (p ^ J - 1) := h_prefix
      _ ≤ ω + κ + (ω' + κ) * (p ^ J - 1) := Nat.add_le_add_right h_global' _
      _ = _ := by nlinarith only [hκq]
  have h_legendre : (p - 1) * (n + padicValNat p n.factorial) ≤ p * n := by
    have hv : (p - 1) * padicValNat p n.factorial ≤ n :=
      (sub_one_mul_padicValNat_factorial n).trans_le (Nat.sub_le _ _)
    calc
      _ = (p - 1) * n + (p - 1) * padicValNat p n.factorial := by ring
      _ ≤ (p - 1) * n + n := Nat.add_le_add_left hv _
      _ = ((p - 1) + 1) * n := by ring
      _ = p * n := by rw [Nat.sub_add_cancel hp_one]
  have h_cost : n + padicValNat p n.factorial ≤ κ := by
    apply Nat.le_of_mul_le_mul_left (c := (p - 1) ^ 2 * p ^ J) _ (by positivity)
    calc
      ((p - 1) ^ 2 * p ^ J) * (n + padicValNat p n.factorial)
          = ((p - 1) * p ^ J) * ((p - 1) * (n + padicValNat p n.factorial)) := by ring
      _ ≤ ((p - 1) * p ^ J) * (p * n) := Nat.mul_le_mul_left _ h_legendre
      _ = p * ((p - 1) * p ^ J * n) := by ring
      _ ≤ p * (ω + (p ^ J - 1) * ω' + κ * p ^ J) := Nat.mul_le_mul_left _ h_n
      _ ≤ (p - 1) ^ 2 * κ * p ^ J := h_budget
      _ = ((p - 1) ^ 2 * p ^ J) * κ := by ring
  exact ⟨n, h_mem, h_cost⟩

/-- The common endpoint of the pure-p and mixed-p/E estimates.
This is extracted from the monomial argument in the existing
`killsCokernel_of_isUnramified`; it has no global jump hypothesis. -/
lemma killsCokernel_of_z_pow_mem_of_isUnramified
    (hk : k.IsUnramified) {s t n : ℕ} {i : k.Letter}
    (h_mem : k.z.val ^ n ∈ S.liftIdeal (p ^ (s + t + 1)) 0 i)
    (h_cost : n + padicValNat p n.factorial ≤ s + t) :
    S.KillsCokernel i s t := by
  have monomial_mem (m : ℕ) :
      p ^ (s + t - m) * k.z.val ^ m ∈ S.liftIdeal (p ^ (s + t + 1)) 0 i := by
    have h_max : p ^ 0 * k.z.val ^ max n m ∈ S.liftIdeal (p ^ (s + t + 1)) 0 i :=
      mem_of_dvd _ (by simp [pow_dvd_pow]) h_mem
    have h_clear : 0 + max n m + padicValNat p (max n m).factorial ≤
        s + t - m + m + padicValNat p m.factorial := by
      rcases max_cases n m with ⟨h_max_eq, -⟩ | ⟨h_max_eq, -⟩ <;> rw [h_max_eq] <;> omega
    exact p_pow_mul_z_pow_mem_liftIdeal_of_le (le_max_right n m) h_max h_clear
  apply liftIdeal_le_of_p_pow_mem (c := s + t) (by simpa using monomial_mem 0)
  suffices h_sum : ∑ m ∈ range (t + 1), p ^ s * (k.z.val ^ m * p ^ (t - m) * t.choose m) ∈
      S.liftIdeal (p ^ (s + t + 1)) 0 i by
    simpa [hk.1, add_pow, Finset.mul_sum] using h_sum
  refine sum_mem fun m _ ↦ mem_of_dvd _ ?_ (monomial_mem m)
  grw [add_tsub_le_assoc]
  exact ⟨t.choose m, by ring⟩

/-- The finite-prefix theorem, including both `p^s` and `p^s E^t` annihilators. -/
lemma killsCokernel_of_unramified_prefix (hk : k.IsUnramified) (s t : ℕ)
    {ω ω' J : ℕ} {i : k.Letter}
    (h_jumps : ∀ j : k.Letter, ∀ u ∈ S.jumpSet j, u ≤ ω)
    (h_next : ∀ j ∈ Icc 1 J, ∀ u ∈ S.jumpSet ((k.letterFrob ^ j) i), u ≤ ω')
    (h_budget : p * (ω + (p ^ J - 1) * ω' + (s + t) * p ^ J) ≤
      (p - 1) ^ 2 * (s + t) * p ^ J) :
    S.KillsCokernel i s t := by
  obtain ⟨n, h_mem, h_cost⟩ :=
    exists_z_pow_mem_liftIdeal_of_unramified_prefix_budget hk h_jumps h_next h_budget
  exact killsCokernel_of_z_pow_mem_of_isUnramified hk h_mem h_cost

/-- Pure-p specialization, to replace the unramified branch of
`killsCokernel_zero_of_jumps_le`. -/
lemma killsCokernel_zero_of_unramified_prefix
    (hk : k.IsUnramified) {ω ω' J κ : ℕ} {i : k.Letter}
    (h_jumps : ∀ j : k.Letter, ∀ u ∈ S.jumpSet j, u ≤ ω)
    (h_next : ∀ j ∈ Icc 1 J, ∀ u ∈ S.jumpSet ((k.letterFrob ^ j) i), u ≤ ω')
    (h_budget : p * (ω + (p ^ J - 1) * ω' + κ * p ^ J) ≤
      (p - 1) ^ 2 * κ * p ^ J) :
    S.KillsCokernel i κ 0 := by
  simpa using killsCokernel_of_unramified_prefix hk κ 0 h_jumps h_next (by simpa using h_budget)

end New.Lift.KummerChart.PairingSide
