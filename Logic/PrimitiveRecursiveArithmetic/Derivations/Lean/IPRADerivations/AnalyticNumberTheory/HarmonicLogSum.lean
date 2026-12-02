import IPRADerivations.AnalyticNumberTheory.HarmonicMertensLower

/-!
# The logarithmic sum for the harmonic logarithm (`pnt_ipra_constructive_2026-11-14`, `sb:log-sum`)

Packet: `analytic-number-theory/pnt_ipra_constructive_2026-11-14`, `selberg.tex`, Lemma `sb:harmonic-finite`,
inequality `sb:log-sum`: `|P_1(y) − (y log y − y)| ≤ log y + 1` for `P_1(y) = Σ_{n≤y} log n`. With the packet's
rational logarithm `λ_K(n) = H_{Kn} − H_K` and a common denominator `F = L!` (`KN ≤ L`), write
`P(N) = Σ_{n≤N} S(Kn, F)`, so that `F P_1(N) = P(N) − N S(K)` and `F λ_K(N) = S(KN) − S(K)`:

* `inc_lower`: `λ_K(n+1) − λ_K(n) ≥ 1/(n+1)` exactly — `S(Kn) + ⌊F/(n+1)⌋ ≤ S(K(n+1))`, from
  `LogElementary.log_lower` (each of the `K` new harmonic terms is at least `1/(K(n+1))`);
* `log_sum`: `Nλ_K(N) − N ≤ P_1(N) ≤ Nλ_K(N) − N + H_N`, i.e. `N S(KN) ≤ P(N) + NF` and
  `P(N) + NF ≤ N S(KN) + S(N)` — one QF induction on `N` with `inc_lower` and
  `HarmonicMertensLower.delta_le` (`n(λ_K(n+1) − λ_K(n)) ≤ 1`).

Since `H_N ≤ λ_K(N) + 1 + 1/K`-type bounds hold (`HarmonicLogPow2`, `LogRefinement`), this is the packet's
`|P_1(y) − (y log y − y)| ≤ log y + 1` at integer `y`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLogSum

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB inst2_h)
open LeanProofs.IPRA.AnalyticNumberTheory.LogElementary (log_lower)
open LeanProofs.IPRA.Analysis.Products (fact)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `(N + 1) ⌊F/(N+1)⌋ = F` for `F = L!`, `N + 1 ≤ L`. -/
theorem fact_quo {N L : PTm n} (h : Γ ⊢[PRAAx] le (succ N) L) :
    Γ ⊢[PRAAx] fact L ≐ succ N * quo (fact L) (succ N) :=
  eq_of_dvd' (Common.succ_pos _) (dvd_fact h)

/-- The unscaled index also lies below the cutoff if its scale is at least one. -/
theorem index_le_of_scaled_le {K N L : PTm n} (hK : Γ ⊢[PRAAx] le one K)
    (hL : Γ ⊢[PRAAx] le (K * N) L) : Γ ⊢[PRAAx] le N L :=
  le_trans (le_congr (one_mul N) (.eqRefl _) (mul_le_mul_right N hK)) hL

/-- `λ_K(N+1) − λ_K(N) ≥ 1/(N+1)`: `S(KN) + ⌊F/(N+1)⌋ ≤ S(K(N+1))` for `F = L!`, `K(N+1) ≤ L`. -/
theorem inc_lower {K N L : PTm n} (hK : Γ ⊢[PRAAx] K ≐ succ (pred K)) (hL : Γ ⊢[PRAAx] le (K * succ N) L) :
    Γ ⊢[PRAAx] le (S (K * N) (fact L) + quo (fact L) (succ N)) (S (K * succ N) (fact L)) := by
  have hX := Combinatorics.Binomial.pos_mul hK (Common.succ_pos N)
  have dv := dvd_congr_left hX.eqSymm (dvd_fact (le_congr hX (.eqRefl _) hL))
  have block := LogRefinement.block_lower hK (eq_of_dvd' hX dv)
  exact le_congr (.eqRefl _) (LogRefinement.S_block K N (fact L)).eqSymm
    (LeanProofs.IPRA.add_le_add_left _ block)

/-- The next scaled harmonic sum is the current sum plus its natural difference. -/
theorem scaled_step_eq (N K F : PTm n) :
    Γ ⊢[PRAAx] S (K * succ N) F ≐ S (K * N) F + monus (S (K * succ N) F) (S (K * N) F) :=
  eq_add_of_le (S_mono F (mul_le_mul_left K (le_succ_self N)))

/-- The adjacent difference is at least `⌊L!/(N+1)⌋` on the factorial mesh. -/
theorem increment_lower {K N L : PTm n} (hK : Γ ⊢[PRAAx] K ≐ succ (pred K))
    (hL : Γ ⊢[PRAAx] le (K * succ N) L) :
    Γ ⊢[PRAAx] le (quo (fact L) (succ N)) (monus (S (K * succ N) (fact L)) (S (K * N) (fact L))) := by
  ipra_le sl (inc_lower hK hL) with natEq (scaled_step_eq N K (fact L))

/-- Multiplying an adjacent difference by its initial index gives at most `F`. -/
theorem increment_upper {K : PTm n} (N F : PTm n) (hK : Γ ⊢[PRAAx] K ≐ succ (pred K)) :
    Γ ⊢[PRAAx] le (N * monus (S (K * succ N) F) (S (K * N) F)) F := by
  ipra_le sl (delta_le N F hK) with 𝔞 N * natEq (scaled_step_eq N K F)

/-! ## The sum `P(N) = Σ_{n≤N} S(Kn)` -/

/-- `S(K(k+1), F)` with parameter `z = (K, F)`. -/
abbrev PB : PTm 2 := S (fstT (var 1) * succ (var 0)) (sndT (var 1))

theorem inst2_PB (k z : PTm n) : inst2 PB k z = S (fstT z * succ k) (sndT z) := by simp [inst2]

abbrev P (N K F : PTm n) : PTm n := ap2 (sumF PB) N (pairT K F)

theorem P_succ (N K F : PTm n) : Γ ⊢[PRAAx] P (succ N) K F ≐ P N K F + S (K * succ N) F := by
  refine (sum_succ' PB N (pairT K F)).eqTrans (congrAdd (.eqRefl _) ?_)
  rw [inst2_PB]
  exact congrAp2 (sumF hB) (congrMul (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)

/-- The two invariants: `N S(KN) ≤ P(N) + NF` and `P(N) + NF ≤ N S(KN) + S(N)`. -/
abbrev I2 (N K L : PTm n) : Fm PTm n :=
  le (N * S (K * N) (fact L)) (P N K (fact L) + N * fact L) ⋏
    le (P N K (fact L) + N * fact L) (N * S (K * N) (fact L) + S N (fact L))

abbrev Hl (k K L N0 : PTm n) : Fm PTm n := le one K ⋏ (le (K * N0) L ⋏ le k N0)

theorem i_zero (K L : PTm n) : Γ ⊢[PRAAx] I2 zero K L := by
  have p0 := natEq (sum_zero (Γ := Γ) PB (pairT K (fact L)))
  have s0 := natEq (sum_zero (Γ := Γ) hB (fact L))
  exact .andI (by ipra_le 0 with -p0) (by ipra_le 0 with p0 - s0)

theorem i_step {k K L N0 : PTm n} (h : Γ ⊢[PRAAx] Hl (succ k) K L N0) (ih : Γ ⊢[PRAAx] I2 k K L) :
    Γ ⊢[PRAAx] I2 (succ k) K L := by
  have hK := Prf.andE₁ h
  have hL := Prf.andE₁ (Prf.andE₂ h)
  have hk := Prf.andE₂ (Prf.andE₂ h)
  have hKp := pos_of_lt_zero hK
  have hKL : Γ ⊢[PRAAx] le (K * succ k) L := le_trans (le_scale K hk) hL
  have eP := natEq (P_succ (Γ := Γ) k K (fact L))
  have dl := delta_le (Γ := Γ) k (fact L) hKp
  have inc := le_scale k (inc_lower hKp hKL)
  have hNL := index_le_of_scaled_le hK hKL
  have eF := natEq (fact_quo hNL)
  have sS : Γ ⊢[PRAAx] S (succ k) (fact L) ≐ S k (fact L) + quo (fact L) (succ k) := by
    have s := sum_succ' (Γ := Γ) hB k (fact L)
    rw [inst2_h] at s
    exact s
  have eSs := natEq sS
  exact .andI (by ipra_le sl (Prf.andE₁ ih) + sl dl with -eP)
    (by ipra_le sl (Prf.andE₂ ih) + sl inc with eP + eF - eSs)

/-- `sb:log-sum` for the harmonic logarithm: `Nλ_K(N) − N ≤ P_1(N) ≤ Nλ_K(N) − N + H_N`, i.e.
`N S(KN) ≤ P(N) + NF` and `P(N) + NF ≤ N S(KN) + S(N)`, for `K ≥ 1`, `KN ≤ L`, `F = L!`. -/
theorem log_sum {N K L : PTm n} (hK : Γ ⊢[PRAAx] le one K) (hL : Γ ⊢[PRAAx] le (K * N) L) :
    Γ ⊢[PRAAx] I2 N K L := by
  let I : Fm PTm (n + 1) := I2 (var 0) (Syn.shift K) (Syn.shift L)
  have hK' := LeanProofs.IPRA.Order.shift_one_le hK
  have hL' : Γ.map Fm.shift ⊢[PRAAx] le (Syn.shift K * Syn.shift N) (Syn.shift L) := by
    simpa [Syn.shift] using LeanProofs.IPRA.Order.shift_le hL
  have h : Γ ⊢[PRAAx] I.subst (Syn.inst N) := by
    refine qfIndUpTo N (⟨le_QF _ _, le_QF _ _⟩) ?_ ?_
    · simpa [I] using (i_zero _ _ : Γ ⊢[PRAAx] I2 zero K L)
    · simp [I, subst_repl_shift]
      exact .impI (i_step (N0 := Syn.shift N)
        (.andI hK'.wk.wk (.andI hL'.wk.wk Prf.hyp0)) Prf.hyp1)
  simpa [I] using h

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLogSum

export_ipra AnalyticNumberTheory.HarmonicLogSum (fact_quo inc_lower)
