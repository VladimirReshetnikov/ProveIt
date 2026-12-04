import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.DivisorRootBound
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Bounds.SieveProductBound

/-!
# An elementary conductor restriction for the literal GRH packet

With `m = d + 1`, `n = t + 100` and `L = 1 + b(2n)`, the literal excess
vanishes whenever `n ≤ 361 (m+1)^7 L^4`. In the case `m ≤ isqrt n`, apply the
sieve product bound at `n` and `2n` and the divisor-pair bound on `τ(m)`.
Larger degrees are covered by the existing elementary wide range.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open RiemannIPRA
open LeanProofs.IPRA.AnalyticNumberTheory.TauParity (tau)
open LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff (absd_le)
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.ConciseIPRA.Syn (var)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms

variable {k : Nat} {Γ : List (Fm PTm k)}

private abbrev logLength (n : PTm k) : PTm k := succ (blog (num 2 * n))

private abbrev allowanceFactor (m n : PTm k) : PTm k := pw (m + num 1) (num 4) * pw (logLength n) (num 2)

/-- The sieve cutoff `361 (m+1)^7 (1+b(2n))^4`. -/
abbrev sieveConductorCutoff (m n : PTm k) : PTm k :=
  num 361 * pw (m + num 1) (num 7) * pw (logLength n) (num 4)

private theorem cutoff_times_degree (m n : PTm k) :
    Γ ⊢[PRAAx] sieveConductorCutoff m n * (num 4 * (m + num 1)) ≐
      num 1444 * (allowanceFactor m n * allowanceFactor m n) := by
  let M := m + num 1
  let L := logLength n
  have regroup : Γ ⊢[PRAAx] sieveConductorCutoff m n * (num 4 * M) ≐
      num 1444 * ((pw M (num 7) * M) * pw L (num 4)) := by
    change Γ ⊢[PRAAx] (num 361 * pw M (num 7) * pw L (num 4)) * (num 4 * M) ≐ _
    ipra_ring
  have m_pow : Γ ⊢[PRAAx] pw M (num 7) * M ≐ pw M (num 4) * pw M (num 4) :=
    (pw_succ M (num 7)).eqSymm.eqTrans
      ((congrAp2 powF (by ipra_ring) (.eqRefl M)).eqTrans (pw_add M (num 4) (num 4)))
  have log_pow : Γ ⊢[PRAAx] pw L (num 4) ≐ pw L (num 2) * pw L (num 2) :=
    (congrAp2 powF (by ipra_ring) (.eqRefl L)).eqTrans (pw_add L (num 2) (num 2))
  refine regroup.eqTrans ((congrMul (.eqRefl _) (congrMul m_pow log_pow)).eqTrans ?_)
  change Γ ⊢[PRAAx] num 1444 * ((pw M (num 4) * pw M (num 4)) * (pw L (num 2) * pw L (num 2))) ≐
    num 1444 * ((pw M (num 4) * pw L (num 2)) * (pw M (num 4) * pw L (num 2)))
  ipra_ring

private theorem sieve_main_term_le {m n : PTm k} (hm : Γ ⊢[PRAAx] le (succ zero) m)
    (hh : Γ ⊢[PRAAx] le (succ zero) (isqrt n)) (hc : Γ ⊢[PRAAx] le n (sieveConductorCutoff m n)) :
    Γ ⊢[PRAAx] le (num 50 * n * tau m) (num 3800 * isqrt n * allowanceFactor m n) := by
  let h := isqrt n
  let F := allowanceFactor m n
  have tau_square : Γ ⊢[PRAAx] le (tau m * tau m) (num 4 * (m + num 1)) :=
    le_trans (sq_le_sq (tau_le_twice_isqrt hm)) (by ipra_le 4 * sl (isqrt_le (Γ := Γ) m) + 4)
  have guarded : Γ ⊢[PRAAx] le (n * (tau m * tau m)) (num 1444 * (F * F)) :=
    le_congr (.eqRefl _) (cutoff_times_degree m n) (Common.mul_le_mul hc tau_square)
  have root_square : Γ ⊢[PRAAx] le n (num 4 * (h * h)) := by
    ipra_le sl (lt_isqrt_succ_sq (Γ := Γ) n) + (3 * 𝔞 h + 1) * sl hh + 1
  have squared := mul_le_mul_left (num 2500) (Common.mul_le_mul root_square guarded)
  change Γ ⊢[PRAAx] le (num 50 * n * tau m) (num 3800 * h * F)
  exact Common.le_of_sq_le (le_congr (by ipra_ring) (by ipra_ring) squared)

private theorem allowance_factor_le (m n : PTm k) :
    Γ ⊢[PRAAx] le (m * (logLength n * logLength n)) (allowanceFactor m n) := by
  have m_pow : Γ ⊢[PRAAx] le m (pw (m + num 1) (num 4)) := by
    refine le_congr (.eqRefl _) (pw_four_eq _).eqSymm ?_
    ipra_le 𝔞 m ^ 4 + 4 * 𝔞 m ^ 3 + 6 * 𝔞 m ^ 2 + 3 * 𝔞 m + 1
  exact Common.mul_le_mul m_pow (le_congr (.eqRefl _) (pw_two_eq _).eqSymm (le_refl _))

private theorem compiled_allowance_factor (d t : PTm k) :
    Γ ⊢[PRAAx] budgetTm d t ≐ num 4000 * allowanceFactor (degreeTm d) (cutoffTm t) := by
  let m := degreeTm d
  let n := cutoffTm t
  let b := blog (num 2 * n)
  have read_length : Γ ⊢[PRAAx] num 1 + b ≐ logLength n :=
    (add_comm _ _).eqTrans (succ_eq_add_one _).eqSymm
  have read_degree := (pw_four_eq (Γ := Γ) (m + num 1)).eqSymm
  have read_square := (congrMul read_length read_length).eqTrans (pw_two_eq (logLength n)).eqSymm
  exact (allowance_poly m n).eqTrans ((congrMul (congrMul (.eqRefl _) read_degree) read_square).eqTrans
    (mul_assoc _ _ _))

private abbrev higherBits (m x : PTm k) : PTm k := succ (blog x) * m * blog x * succ (isqrt x)

private theorem sieve_higher_term_le {m n x c : PTm k}
    (hlog : Γ ⊢[PRAAx] le (blog x) (blog (num 2 * n)))
    (hroot : Γ ⊢[PRAAx] le (c * succ (isqrt x)) (num 3 * isqrt n)) :
    Γ ⊢[PRAAx] le (c * higherBits m x) (num 3 * isqrt n * allowanceFactor m n) := by
  have width : Γ ⊢[PRAAx] le (succ (blog x) * m * blog x) (logLength n * m * logLength n) :=
    Common.mul_le_mul (mul_le_mul_right m (Order.succ_le_succ hlog)) (le_trans hlog (le_succ_self _))
  exact le_trans (le_congr (by unfold higherBits; ipra_ring) (by ipra_ring) (Common.mul_le_mul width hroot))
    (mul_le_mul_left (num 3 * isqrt n) (allowance_factor_le m n))

private theorem sieve_signed_of_small_modulus (d t : PTm k)
    (hmx : Γ ⊢[PRAAx] le (degreeTm d) (isqrt (cutoffTm t)))
    (hc : Γ ⊢[PRAAx] le (cutoffTm t) (sieveConductorCutoff (degreeTm d) (cutoffTm t))) :
    Γ ⊢[PRAAx] le (hiTm d t) ((loTm d t + loTm d t) + isqrt (cutoffTm t) * budgetTm d t) ⋏
      le (loTm d t + loTm d t) (hiTm d t + isqrt (cutoffTm t) * budgetTm d t) := by
  let m := degreeTm d
  let n := cutoffTm t
  let h := isqrt n
  let F := allowanceFactor m n
  let main := num 50 * n * tau m
  let error := num 3 * h * F
  have hm : Γ ⊢[PRAAx] le (succ zero) m := degree_one_le d
  have hn : Γ ⊢[PRAAx] le (num 16) n := by
    change Γ ⊢[PRAAx] le (num 16) (t + num 100)
    ipra_le 𝔞 t + 84
  have n₂ : Γ ⊢[PRAAx] le n (num 2 * n) := by ipra_le 𝔞 n
  have h₂ : Γ ⊢[PRAAx] le (num 2) h := Isqrt.le_of_sq_le (le_trans (by ipra_le 12) hn)
  have m₂ : Γ ⊢[PRAAx] le m (isqrt (num 2 * n)) :=
    le_trans hmx (Isqrt.le_of_sq_le (le_trans (isqrt_le n) n₂))
  have main_le : Γ ⊢[PRAAx] le main (num 3800 * h * F) := sieve_main_term_le hm (le_trans le_one_two h₂) hc
  have price : Γ ⊢[PRAAx] le (main + error) (h * budgetTm d t) := by
    refine le_congr (.eqRefl _) (congrMul (.eqRefl h) (compiled_allowance_factor d t).eqSymm) ?_
    change Γ ⊢[PRAAx] le (main + num 3 * h * F) (h * (num 4000 * F))
    ipra_le sl main_le + 197 * 𝔞 h * 𝔞 F
  have high_root : Γ ⊢[PRAAx] le (succ zero * succ (isqrt (num 2 * n))) (num 3 * h) := by
    ipra_le sl (root_double_le (Γ := Γ) n) + sl h₂
  have low_root : Γ ⊢[PRAAx] le (num 2 * succ h) (num 3 * h) := by ipra_le sl h₂
  have hi : Γ ⊢[PRAAx] le (hiTm d t) (main + error) := by
    have b := prime_product_bits_le_sieve hm (le_trans hn n₂) m₂
    have read : Γ ⊢[PRAAx] le (hiTm d t) (main + higherBits m (num 2 * n)) :=
      le_congr (readLogProduct m (num 2 * n)).eqSymm (congrAdd (by dsimp [main]; ipra_ring) (.eqRefl _)) b
    have bound := sieve_higher_term_le (m := m) (le_refl (blog (num 2 * n))) high_root
    exact le_trans read (add_le_add_left main (le_congr (one_mul _) (.eqRefl _) bound))
  have lo : Γ ⊢[PRAAx] le (loTm d t + loTm d t) (main + error) := by
    have b := prime_product_bits_le_sieve hm hn hmx
    have read : Γ ⊢[PRAAx] le (loTm d t) (num 25 * n * tau m + higherBits m n) :=
      le_congr (readLogProduct m n).eqSymm (.eqRefl _) b
    have twice : Γ ⊢[PRAAx] le (loTm d t + loTm d t) (main + num 2 * higherBits m n) :=
      le_congr (by ipra_ring) (by dsimp [main]; ipra_ring) (mul_le_mul_left (num 2) read)
    exact le_trans twice (add_le_add_left main (sieve_higher_term_le (blog_mono n₂) low_root))
  exact .andI (le_trans (le_trans hi price) (le_add_left _ _)) (le_trans (le_trans lo price) (le_add_left _ _))

private theorem wide_of_large_modulus (d t : PTm k) (h : Γ ⊢[PRAAx] lt (isqrt (cutoffTm t)) (degreeTm d)) :
    Γ ⊢[PRAAx] le (cutoffTm t) (wideK (degreeTm d) * wideK (degreeTm d)) := by
  let m := degreeTm d
  let n := cutoffTm t
  have e := succ_eq_add_one (Γ := Γ) (isqrt n)
  have upper : Γ ⊢[PRAAx] le n (succ (isqrt n) * succ (isqrt n)) :=
    le_of_lt (lt_congr (.eqRefl _) (congrMul e.eqSymm e.eqSymm) (lt_isqrt_succ_sq n))
  have wide : Γ ⊢[PRAAx] le m (wideK m) := by
    change Γ ⊢[PRAAx] le m (num 500 * ((m + num 1) * (m + num 1) * (m + num 1)))
    ipra_le 500 * 𝔞 m ^ 3 + 1500 * 𝔞 m ^ 2 + 1499 * 𝔞 m + 500
  exact le_trans upper (sq_le_sq (le_trans h wide))

/-- Both signed bit comparisons hold throughout the elementary sieve range. -/
theorem sieve_conductor_signed_bounds (d t : PTm k)
    (hc : Γ ⊢[PRAAx] le (cutoffTm t) (sieveConductorCutoff (degreeTm d) (cutoffTm t))) :
    Γ ⊢[PRAAx] le (hiTm d t) ((loTm d t + loTm d t) + isqrt (cutoffTm t) * budgetTm d t) ⋏
      le (loTm d t + loTm d t) (hiTm d t + isqrt (cutoffTm t) * budgetTm d t) := by
  refine .orE (lt_or_le (isqrt (cutoffTm t)) (degreeTm d)) ?_
    (sieve_signed_of_small_modulus d t Prf.hyp0 hc.wk)
  have wide := wide_of_large_modulus d t (Prf.hyp0 (Γ := Γ))
  exact .andI (wide_forward degree_bound_closed d t wide) (wide_backward degree_bound_closed d t wide)

/-- The literal GRH excess vanishes in the elementary sieve range. -/
theorem sieve_conductor_excess_zero (d t : PTm k)
    (hc : Γ ⊢[PRAAx] le (cutoffTm t) (sieveConductorCutoff (degreeTm d) (cutoffTm t))) :
    Γ ⊢[PRAAx] app excess (five d zero zero (succ zero) t) ≐ zero := by
  have bounds := sieve_conductor_signed_bounds d t hc
  exact (readExcess d t).eqTrans (excess_zero_of_gap (absd_le bounds.andE₁ bounds.andE₂) (isqrt_le _))


/-- The inputs above the elementary sieve cutoff. -/
abbrev sieveLargeRange : Fm PTm 2 :=
  lt (sieveConductorCutoff (degreeTm (var 1)) (cutoffTm (var 0))) (cutoffTm (var 0))

/-- The two ratio premises are sufficient on the inputs above both elementary cutoffs. -/
theorem grh_of_sieve_conductor_ratio_bounds
    (forward : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶ ratioForward)
    (backward : ([] : List (Fm PTm 2)) ⊢[PRAAx] (largeRange ⋏ sieveLargeRange) ⟶ ratioBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH := by
  let d : PTm 2 := var 1
  let t : PTm 2 := var 0
  let n := cutoffTm t
  let m := degreeTm d
  have bounds : ([] : List (Fm PTm 2)) ⊢[PRAAx] forwardBound ⋏ backwardBound := by
    refine .orE (lt_or_le (wideK m * wideK m) n) ?_ ?_
    · refine .orE (lt_or_le (sieveConductorCutoff m n) n) ?_ (sieve_conductor_signed_bounds d t Prf.hyp0)
      have ranges : ([sieveLargeRange, largeRange] : List (Fm PTm 2)) ⊢[PRAAx] largeRange ⋏ sieveLargeRange :=
        .andI Prf.hyp1 Prf.hyp0
      exact .andI (forward_of_ratio (.impE forward.wk.wk ranges)) (backward_of_ratio (.impE backward.wk.wk ranges))
    · exact .andI (wide_forward degree_bound_closed d t Prf.hyp0) (wide_backward degree_bound_closed d t Prf.hyp0)
  exact grh_of_signed_bounds bounds.andE₁ bounds.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
