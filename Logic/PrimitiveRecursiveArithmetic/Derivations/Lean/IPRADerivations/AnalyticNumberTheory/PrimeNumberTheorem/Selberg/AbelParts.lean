import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Selberg.AbsDiff

/-!
# Finite summation by parts with signed increments (`pnt_ipra_constructive_2026-11-14`, `sb:finite-abel`)

Packet: `analytic-number-theory/pnt_ipra_constructive_2026-11-14`, `selberg.tex`, proof of Lemma `sb:weighted-sum`:
"The exact finite summation-by-parts identity is
`Σ_{n=1}^N (a(n) − 2 log n) g_n = Δ_N g_{N+1} + Σ_{n=1}^N Δ_n (g_n − g_{n+1})` (`sb:finite-abel`)." The increments
`g_n − g_{n+1}` have no sign, so in ℕ they are split into `g_n ∸ g_{n+1}` and `g_{n+1} ∸ g_n`. For coefficient and
value bodies `a`, `g` with `A(n) = Σ_{k≤n} a(k)`:

  `Σ_{n≤N} a(n) g(n) + Σ_{n≤N} A(n)(g(n+1) ∸ g(n)) = A(N) g(N+1) + Σ_{n≤N} A(n)(g(n) ∸ g(n+1))`

(`abel_parts`, one closed QF induction; `max_eq`: `b + (c ∸ b) = c + (b ∸ c)`).
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.AbelParts

open_ipra exports

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `b + (c ∸ b) = c + (b ∸ c)` (both are `max(b, c)`). -/
theorem max_eq (b c : PTm n) : Γ ⊢[PRAAx] b + monus c b ≐ c + monus b c :=
  (add_comm _ _).eqTrans ((monus_max c b).eqTrans (add_comm _ _))

section Parts

variable (a g : PTm 2)

/-- `a(n) g(n)`. -/
abbrev agB : PTm 2 := a * g
/-- `A(n)(g(n+1) ∸ g(n))`. -/
abbrev upB : PTm 2 := ap2 (sumF a) (succ (var 0)) (var 1) * monus (Syn.subst ![succ (var 0), var 1] g) g
/-- `A(n)(g(n) ∸ g(n+1))`. -/
abbrev dnB : PTm 2 := ap2 (sumF a) (succ (var 0)) (var 1) * monus g (Syn.subst ![succ (var 0), var 1] g)

theorem inst2_g1 (k y : PTm n) : Syn.subst ![k, y] (Syn.subst ![succ (var 0), var 1] g) = inst2 g (succ k) y :=
  inst2_shiftBody g k y

theorem inst2_agB (k y : PTm n) : inst2 (agB a g) k y = inst2 a k y * inst2 g k y := by simp [inst2]

theorem inst2_upB (k y : PTm n) :
    inst2 (upB a g) k y = ap2 (sumF a) (succ k) y * monus (inst2 g (succ k) y) (inst2 g k y) := by
  ipra_ind_simp [upB, inst2, subst_ap2]
  rw [inst2_g1]; simp [inst2]

theorem inst2_dnB (k y : PTm n) :
    inst2 (dnB a g) k y = ap2 (sumF a) (succ k) y * monus (inst2 g k y) (inst2 g (succ k) y) := by
  ipra_ind_simp [dnB, inst2, subst_ap2]
  rw [inst2_g1]; simp [inst2]

/-- The invariant, over `0 = N`, `1 = y`. -/
abbrev partsF : Fm PTm 2 :=
  ap2 (sumF (agB a g)) (succ (var 0)) (var 1) + ap2 (sumF (upB a g)) (succ (var 0)) (var 1) ≐
    ap2 (sumF a) (succ (var 0)) (var 1) * inst2 g (succ (var 0)) (var 1) +
      ap2 (sumF (dnB a g)) (succ (var 0)) (var 1)

private theorem extend_parts {N y : PTm n} (ih : Γ ⊢[PRAAx]
      ap2 (sumF (agB a g)) (N) y + ap2 (sumF (upB a g)) (N) y ≐
        ap2 (sumF a) (N) y * inst2 g (N) y + ap2 (sumF (dnB a g)) (N) y) :
    Γ ⊢[PRAAx] ap2 (sumF (agB a g)) (succ N) y + ap2 (sumF (upB a g)) (succ N) y ≐
      ap2 (sumF a) (succ N) y * inst2 g (succ N) y + ap2 (sumF (dnB a g)) (succ N) y := by
  have s1 := sum_succ' (Γ := Γ) (agB a g) (N) y; rw [inst2_agB] at s1
  have s2 := sum_succ' (Γ := Γ) (upB a g) (N) y; rw [inst2_upB] at s2
  have s3 := sum_succ' (Γ := Γ) (dnB a g) (N) y; rw [inst2_dnB] at s3
  ipra_lc natEq s1 + natEq s2 - natEq s3 + natEq ih - 𝔞 (inst2 g (N) y) * natEq (sum_succ' a (N) y) +
    𝔞 (ap2 (sumF a) (succ N) y) * natEq (max_eq (inst2 g (N) y) (inst2 g (succ N) y))

theorem parts_step {N y : PTm n} (ih : Γ ⊢[PRAAx]
      ap2 (sumF (agB a g)) (succ N) y + ap2 (sumF (upB a g)) (succ N) y ≐
        ap2 (sumF a) (succ N) y * inst2 g (succ N) y + ap2 (sumF (dnB a g)) (succ N) y) :
    Γ ⊢[PRAAx] ap2 (sumF (agB a g)) (succ (succ N)) y + ap2 (sumF (upB a g)) (succ (succ N)) y ≐
      ap2 (sumF a) (succ (succ N)) y * inst2 g (succ (succ N)) y + ap2 (sumF (dnB a g)) (succ (succ N)) y :=
  extend_parts a g ih

theorem parts_zero (y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (agB a g)) (succ zero) y + ap2 (sumF (upB a g)) (succ zero) y ≐
      ap2 (sumF a) (succ zero) y * inst2 g (succ zero) y + ap2 (sumF (dnB a g)) (succ zero) y := by
  refine extend_parts a g ?_
  exact (congrAdd (sum_zero _ _) (sum_zero _ _)).eqTrans
    ((congrAdd (mul_eq_zero_of_left (sum_zero _ _)) (sum_zero _ _)).eqSymm)

private theorem parts₀ : ([] : List (Fm PTm 2)) ⊢[PRAAx] partsF a g := by
  ipra_ind [subst_ap2, subst_inst2]
  · exact parts_zero a g _
  · exact parts_step a g Prf.hyp0

/-- Summation by parts: `Σ a g + Σ A (g' ∸ g) = A(N) g(N+1) + Σ A (g ∸ g')`. -/
theorem abel_parts (N y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (agB a g)) (succ N) y + ap2 (sumF (upB a g)) (succ N) y ≐
      ap2 (sumF a) (succ N) y * inst2 g (succ N) y + ap2 (sumF (dnB a g)) (succ N) y := by
  have i := inst (Γ := Γ) (parts₀ a g) (![N, y] : Fin 2 → PTm n)
  simpa using i

end Parts

end LeanProofs.IPRA.AnalyticNumberTheory.AbelParts
