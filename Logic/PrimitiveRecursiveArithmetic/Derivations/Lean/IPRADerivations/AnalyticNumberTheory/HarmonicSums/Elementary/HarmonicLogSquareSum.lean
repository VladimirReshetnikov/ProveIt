import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicLogSum

/-!
# The square-logarithm sum for the harmonic logarithm (`pnt_ipra_constructive_2026-11-14`, `sb:log-square-sum`)

Packet: `analytic-number-theory/pnt_ipra_constructive_2026-11-14`, `selberg.tex`, Lemma `sb:harmonic-finite`,
inequality `sb:log-square-sum`: `|P_2(y) − y((log y)² − 2 log y + 2)| ≤ (log y)² + 2` for
`P_2(y) = Σ_{n≤y} (log n)²`. With the packet's rational logarithm `λ_K(n) = H_{Kn} − H_K`, a common denominator
`F = L!` and `u_n = F λ_K(n) = S(Kn) ∸ S(K)` (`F²`-units), write `Q(N) = Σ_{n≤N} u_n²` and
`G(N) = N(u_N² − 2F u_N + 2F²)` (`F² · y((log y)² − 2 log y + 2)`):

* `log_square_sum`: for `N ≥ 1`, `−2F S(N) ≤ Q(N) − G(N) ≤ F u_N + 2 u_N S(N)`, i.e.
  `−2H_N ≤ P_2(N) − N(λ² − 2λ + 2) ≤ λ + 2λH_N` (`λ = λ_K(N)`), the packet's bound with `H_N ≤ λ + 1 + ⋯`.

One QF induction on `N = k + 1` (the step `0 → 1` is excluded: `λ(0)` is meaningless). The increment of
`G` is `G(N+1) − G(N) − u_{N+1}² = −Fδ − ε(u + u' − 2F)` with `δ = u' − u` and `ε = F − Nδ`; the step uses
`HarmonicLogSum.inc_lower` (`δ ≥ ⌊F/(N+1)⌋ = q`) and `HarmonicMertensLower.delta_le` (`Nδ ≤ F`, i.e.
`0 ≤ ε ≤ q`). The step certificates were found by exact polynomial residuals (`(N+1)q = F`,
`Q(N+1) = Q(N) + u'²`, `S(N+1) = S(N) + q`).
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLogSquareSum

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open LeanProofs.IPRA.Analysis.Products (fact)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `u_N = F λ_K(N) = S(KN) ∸ S(K)`. -/
abbrev U (N K F : PTm n) : PTm n := monus (S (K * N) F) (S K F)

private theorem scaled_sum_paired (N K F : PTm n) :
    Γ ⊢[PRAAx] S (fstT (pairT K F) * N) (sndT (pairT K F)) ≐ S (K * N) F :=
  congrAp2 (sumF hB) (congrMul (fst_pair _ _) (.eqRefl _)) (snd_pair _ _)

/-- Read back a logarithm observation at the paired parameters `(K, F)`. -/
theorem U_paired (N K F : PTm n) :
    Γ ⊢[PRAAx] U N (fstT (pairT K F)) (sndT (pairT K F)) ≐ U N K F :=
  congrMonus (scaled_sum_paired N K F) (congrAp2 (sumF hB) (fst_pair _ _) (snd_pair _ _))

/-- Read back the adjacent difference of two harmonic sums at `(K, F)`. -/
theorem delta_paired (N K F : PTm n) :
    Γ ⊢[PRAAx] monus (S (fstT (pairT K F) * succ N) (sndT (pairT K F)))
      (S (fstT (pairT K F) * N) (sndT (pairT K F))) ≐ monus (S (K * succ N) F) (S (K * N) F) :=
  congrMonus (scaled_sum_paired (succ N) K F) (scaled_sum_paired N K F)

theorem U_zero (K F : PTm n) : Γ ⊢[PRAAx] U zero K F ≐ zero :=
  monus_eq_zero_of_left_zero ((congrAp2 (sumF hB) (mul_zero K) (.eqRefl F)).eqTrans (sum_zero _ _))

/-- The first logarithm observation is zero. -/
theorem U_one (K F : PTm n) : Γ ⊢[PRAAx] U (succ zero) K F ≐ zero :=
  (congrMonus (congrAp2 (sumF hB) (Common.mul_one_right K) (.eqRefl F)) (.eqRefl _)).eqTrans (le_refl _)

/-- Scaling the index by a term at least one cannot decrease the harmonic sum. -/
theorem S_le_scaled {N : PTm n} (K F : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le (S K F) (S (K * N) F) :=
  S_mono F (le_congr (Common.mul_one_right K) (.eqRefl _) (mul_le_mul_left K hN))

/-- Above index zero, the adjacent harmonic increment is also the logarithm increment. -/
theorem U_increment (N K F : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] U N K F + monus (S (K * succ N) F) (S (K * N) F) ≐ U (succ N) K F := by
  have fromAnchor := eq_add_of_le (S_le_scaled K F hN)
  exact (Common.monus_of_eq ((HarmonicLogSum.scaled_step_eq N K F).eqTrans
    ((congrAdd fromAnchor (.eqRefl _)).eqTrans (add_assoc _ _ _)))).eqSymm

/-- Multiplying by a coefficient that vanishes at zero extends the increment law to that index. -/
theorem U_increment_mul (N K F M : PTm n) (h0 : ((N ≐ zero) :: Γ) ⊢[PRAAx] M ≐ zero) :
    Γ ⊢[PRAAx] M * (U N K F + monus (S (K * succ N) F) (S (K * N) F)) ≐ M * U (succ N) K F := by
  refine .orE (zero_or_succ N) ?_ ?_
  · exact (Mobius.zero_mul_l h0 _).eqTrans (Mobius.zero_mul_l h0 _).eqSymm
  · exact congrMul (.eqRefl _) (U_increment N K F (Common.one_le_of_pos Prf.hyp0))

/-- `u_{k+1}` with parameter `z = (K, F)`. -/
abbrev uB : PTm 2 := monus (S (fstT (var 1) * succ (var 0)) (sndT (var 1))) (S (fstT (var 1)) (sndT (var 1)))
abbrev QB : PTm 2 := uB * uB

theorem inst2_QB (k z : PTm n) : inst2 QB k z =
    monus (S (fstT z * succ k) (sndT z)) (S (fstT z) (sndT z)) *
      monus (S (fstT z * succ k) (sndT z)) (S (fstT z) (sndT z)) := by simp [inst2]

/-- `Q(N) = Σ_{n≤N} u_n²`. -/
abbrev Qs (N K F : PTm n) : PTm n := ap2 (sumF QB) N (pairT K F)

theorem Q_succ (N K F : PTm n) : Γ ⊢[PRAAx] Qs (succ N) K F ≐ Qs N K F + U (succ N) K F * U (succ N) K F := by
  refine (sum_succ' QB N (pairT K F)).eqTrans (congrAdd (.eqRefl _) ?_)
  rw [inst2_QB]
  exact congrMul (U_paired (succ N) K F) (U_paired (succ N) K F)

theorem S_succ (N F : PTm n) : Γ ⊢[PRAAx] S (succ N) F ≐ S N F + quo F (succ N) :=
  Harmonic.S_at_succ N F

/-- The invariant at `N = k + 1`: upper and lower bounds for `Q(N) − G(N)`. -/
abbrev J (k K L : PTm n) : Fm PTm n :=
  le (Qs (succ k) K (fact L) + two * (succ k * (fact L * U (succ k) K (fact L))))
      (succ k * (U (succ k) K (fact L) * U (succ k) K (fact L)) + two * (succ k * (fact L * fact L)) +
        fact L * U (succ k) K (fact L) + two * (U (succ k) K (fact L) * S (succ k) (fact L))) ⋏
    le (succ k * (U (succ k) K (fact L) * U (succ k) K (fact L)) + two * (succ k * (fact L * fact L)))
      (Qs (succ k) K (fact L) + two * (succ k * (fact L * U (succ k) K (fact L))) +
        two * (fact L * S (succ k) (fact L)))

abbrev Hq (k K L N0 : PTm n) : Fm PTm n := le one K ⋏ (le (K * N0) L ⋏ le (succ k) N0)

theorem j_zero (K L : PTm n) : Γ ⊢[PRAAx] J zero K L := by
  let F := fact L
  have u0 := U_one (Γ := Γ) K F
  have square0 : Γ ⊢[PRAAx] U one K F * U one K F ≐ zero := mul_eq_zero_of_left u0
  have q0 := (Q_succ zero K F).eqTrans ((add_eq_of_right_zero square0).eqTrans (sum_zero QB _))
  have vanishes : Γ ⊢[PRAAx] Qs one K F + two * (one * (F * U one K F)) ≐ zero :=
    (add_eq_of_right_zero (mul_eq_zero_of_right (mul_eq_zero_of_right
      (mul_eq_zero_of_right u0)))).eqTrans q0
  refine .andI (le_congr vanishes.eqSymm (.eqRefl _) (zero_le _)) ?_
  have left := (add_eq_of_left_zero (mul_eq_zero_of_right (a := one) square0)).eqTrans
    (congrMul (.eqRefl two) (one_mul (F * F)))
  have right := (add_eq_of_left_zero vanishes).eqTrans
    (congrMul (.eqRefl two) (congrMul (.eqRefl F) (Harmonic.S_at_one F)))
  exact le_congr left.eqSymm right.eqSymm (le_refl (two * (F * F)))

theorem j_step {k K L N0 : PTm n} (h : Γ ⊢[PRAAx] Hq (succ k) K L N0) (ih : Γ ⊢[PRAAx] J k K L) :
    Γ ⊢[PRAAx] J (succ k) K L := by
  have hK := Prf.andE₁ h
  have hL := Prf.andE₁ (Prf.andE₂ h)
  have hk := Prf.andE₂ (Prf.andE₂ h)
  have hKp := pos_of_lt_zero hK
  have hKL : Γ ⊢[PRAAx] le (K * succ (succ k)) L := le_trans (le_scale K hk) hL
  have hNL := HarmonicLogSum.index_le_of_scaled_le hK hKL
  have inc := HarmonicLogSum.increment_lower hKp hKL
  have dl := HarmonicLogSum.increment_upper (succ k) (fact L) hKp
  have step := U_increment (Γ := Γ) (succ k) K (fact L) (Common.one_le_succ k)
  have f2 := le_congr (.eqRefl _) step (add_le_add_left _ inc)
  have scaledStep := (mul_add _ _ _).eqSymm.eqTrans (congrMul (.eqRefl (succ k)) step)
  have f3 := le_congr scaledStep (.eqRefl _) (add_le_add_left _ dl)
  have eQ := natEq (Q_succ (Γ := Γ) (succ k) K (fact L))
  have eS := natEq (S_succ (Γ := Γ) (succ k) (fact L))
  have eF := natEq (fact_quo hNL)
  have a1 := le_scale (succ k * (U (succ k) K (fact L) + U (succ (succ k)) K (fact L))) f2
  have a2 := le_scale (quo (fact L) (succ (succ k))) f2
  have a3 := le_scale (two * fact L) f3
  have a4 := le_scale (two * S (succ k) (fact L)) f2
  have b1 := le_scale (fact L) f2
  have b2 := le_scale (U (succ k) K (fact L) + U (succ (succ k)) K (fact L)) f3
  have b3 := le_scale (two * (fact L * succ k)) f2
  refine .andI ?_ ?_
  · ipra_le sl (Prf.andE₁ ih) + sl a1 + sl a2 +
        𝔞 (quo (fact L) (succ (succ k))) * 𝔞 (quo (fact L) (succ (succ k))) + sl a3 + sl a4 +
        2 * 𝔞 (quo (fact L) (succ (succ k))) * 𝔞 (S (succ k) (fact L)) with
      eQ - 2 * 𝔞 (U (succ (succ k)) K (fact L)) * eS +
        (𝔞 (U (succ k) K (fact L)) + 𝔞 (U (succ (succ k)) K (fact L))) * eF
  · ipra_le sl (Prf.andE₂ ih) + sl b1 + 𝔞 (fact L) * 𝔞 (quo (fact L) (succ (succ k))) + sl b2 + sl b3 with
      -eQ - 2 * 𝔞 (fact L) * eS + 2 * 𝔞 (fact L) * eF

/-- `sb:log-square-sum` for the harmonic logarithm at `N = k + 1`:
`−2F S(N) ≤ Q(N) − G(N) ≤ F u_N + 2 u_N S(N)` for `K ≥ 1`, `KN ≤ L`, `F = L!`. -/
theorem log_square_sum {k K L : PTm n} (hK : Γ ⊢[PRAAx] le one K) (hL : Γ ⊢[PRAAx] le (K * succ k) L) :
    Γ ⊢[PRAAx] J k K L := by
  let I : Fm PTm (n + 1) := J (var 0) (Syn.shift K) (Syn.shift L)
  have hK' := LeanProofs.IPRA.Order.shift_one_le hK
  have hL' : Γ.map Fm.shift ⊢[PRAAx] le (Syn.shift K * succ (Syn.shift k)) (Syn.shift L) := by
    simpa [Syn.shift] using LeanProofs.IPRA.Order.shift_le hL
  have h : Γ ⊢[PRAAx] I.subst (Syn.inst k) := by
    refine qfIndUpTo k (⟨le_QF _ _, le_QF _ _⟩) ?_ ?_
    · simpa [I] using (j_zero _ _ : Γ ⊢[PRAAx] J zero K L)
    · simp [I, subst_repl_shift]
      exact .impI (j_step (N0 := succ (Syn.shift k))
        (.andI hK'.wk.wk (.andI hL'.wk.wk (LeanProofs.IPRA.Order.succ_le_succ Prf.hyp0))) Prf.hyp1)
  simpa [I] using h

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicLogSquareSum
