import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiPowTwo
import IPRADerivations.DiophantineNumberTheory.Hurwitz

/-!
# The dyadic lower bound for harmonic numbers

Packet: `analytic-number-theory/prime_reciprocal_ipra_2026-11-15`, Lemma `lem:dyadic`:
`H_{2^{2t}} ≥ 1 + t`, in the integer form `NumH_N ≥ (1 + t) N!` for `N = 2^{2t}`, where
`NumH_N = ∑_{m=1}^{N} N!/m` (Definition `def:harmonic`).

Write `S(N, F) = ∑_{i<N} ⌊F/(i+1)⌋`. Floors only help a lower bound, and only `2^r ∣ F` is needed:

* `quo_anti`: `⌊F/d₂⌋ ≤ ⌊F/d₁⌋` for `1 ≤ d₁ ≤ d₂`;
* `block`: `S(2^j) + d ⌊F/2^{j+1}⌋ ≤ S(2^j + d)` for `d ≤ 2^j` (each new denominator is `≤ 2^{j+1}`);
* `dyadic`: `2^j ∣ F → (2 + j) F ≤ 2 S(2^j, F)`, by induction on `j`: the block `2^j < m ≤ 2^{j+1}`
  adds `2^j ⌊F/2^{j+1}⌋ = F/2`;
* `harmonic_dyadic`: `(1 + t) N! ≤ NumH_N` for `N = 2^{2t}`, as `2^{2t} ∣ (2^{2t})!`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.Harmonic

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.AnalyticNumberTheory.PhiDouble (two_pos')
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.DiophantineNumberTheory.Hurwitz (add_le_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `⌊F/d₂⌋ ≤ ⌊F/d₁⌋` for `1 ≤ d₁ ≤ d₂`. -/
theorem quo_anti {F d₁ d₂ : PTm n} (h₁ : Γ ⊢[PRAAx] d₁ ≐ succ (pred d₁)) (h : Γ ⊢[PRAAx] le d₁ d₂) :
    Γ ⊢[PRAAx] le (quo F d₂) (quo F d₁) := by
  have positive := Common.pos_of_one_le (le_trans (Common.one_le_of_pos h₁) h)
  exact Division.le_quo_of_mul_le h₁ (le_trans (mul_le_mul_right _ h) (Division.mul_quo_le positive))

/-! ## The sums -/

/-- `⌊F/(i+1)⌋` over `0 = i`, `1 = F`. -/
abbrev hB : PTm 2 := quo (var 1) (succ (var 0))

theorem inst2_h (i F : PTm n) : inst2 hB i F = quo F (succ i) := by simp [inst2]

/-- `S(N, F) = ∑_{i<N} ⌊F/(i+1)⌋`. -/
abbrev S (N F : PTm n) : PTm n := ap2 (sumF hB) N F

theorem pw2_pos (j : PTm n) : Γ ⊢[PRAAx] pw two j ≐ succ (pred (pw two j)) := pw_pos' two_pos' j

/-- Read a term of the harmonic sum after its first `M` terms. -/
theorem tail_at (i M F : PTm n) : Γ ⊢[PRAAx] inst2 (offB hB) i (pairT M F) ≐ quo F (succ (M + i)) := by
  refine (inst2_offB_pair hB i M F).eqTrans ?_
  rw [inst2_h]
  exact .eqRefl _

/-- Any denominator reaching the end of a tail gives a lower bound on all its terms. -/
theorem tail_lower {M d B : PTm n} (F : PTm n) (h : Γ ⊢[PRAAx] le (M + d) B) :
    Γ ⊢[PRAAx] le (S M F + d * quo F B) (S (M + d) F) := by
  refine le_congr (.eqRefl _) (sum_split hB M d F).eqSymm
    (add_le_add (le_refl _) (uniform_bound_le_sum (offB hB) (.allI (.impI ?_))))
  rw [show Syn.shift (pairT M F) = pairT (Syn.shift M) (Syn.shift F) by simp [Syn.shift],
    show Syn.shift (quo F B) = quo (Syn.shift F) (Syn.shift B) by simp [Syn.shift]]
  have shifted : Γ.map Fm.shift ⊢[PRAAx] le (Syn.shift M + Syn.shift d) (Syn.shift B) := by
    simpa [Syn.shift] using Order.shift_le h
  let Δ := lt (var 0) (Syn.shift d) :: Γ.map Fm.shift
  have hi : Δ ⊢[PRAAx] lt (var 0) (Syn.shift d) := Prf.hyp0
  have range : Δ ⊢[PRAAx] le (succ (Syn.shift M + var 0)) (Syn.shift B) := by
    exact le_trans (le_congr (add_succ _ _) (.eqRefl _)
      (DiophantineNumberTheory.Hurwitz.add_le_add (le_refl (Syn.shift M)) hi)) shifted.wk
  exact le_congr (.eqRefl _) (tail_at _ _ _).eqSymm (quo_anti (Common.succ_pos _) range)

theorem block (d F j : PTm n) (h : Γ ⊢[PRAAx] le d (pw two j)) :
    Γ ⊢[PRAAx] le (S (pw two j) F + d * quo F (pw two (succ j))) (S (pw two j + d) F) :=
  tail_lower F (le_congr (.eqRefl _) ((pw_succ _ _).eqTrans (by ipra_ring)).eqSymm
    (add_le_add (le_refl _) h))

set_option linter.unusedVariables false in
theorem block_step {d F j : PTm n}
    (ih : Γ ⊢[PRAAx] le d (pw two j) ⟶
      le (S (pw two j) F + d * quo F (pw two (succ j))) (S (pw two j + d) F))
    (h : Γ ⊢[PRAAx] le (succ d) (pw two j)) :
    Γ ⊢[PRAAx] le (S (pw two j) F + succ d * quo F (pw two (succ j))) (S (pw two j + succ d) F) :=
  block (succ d) F j h

/-! ## The dyadic induction -/

/-- Appending one term adds the quotient at the new denominator. -/
theorem S_at_succ (N F : PTm n) : Γ ⊢[PRAAx] S (succ N) F ≐ S N F + quo F (succ N) := by
  simpa only [inst2_h] using sum_succ' (Γ := Γ) hB N F

/-- The singleton harmonic sum is the mesh. -/
theorem S_at_one (F : PTm n) : Γ ⊢[PRAAx] S one F ≐ F := by
  refine (sum_singleton hB F).eqTrans ?_
  rw [inst2_h]
  exact Division.quo_eq_mul (.eqRefl _) (one_mul F).eqSymm

theorem S_one (F : PTm n) : Γ ⊢[PRAAx] S (pw two zero) F ≐ F :=
  (congrAp2 (sumF hB) (pw_zero _) (.eqRefl _)).eqTrans (S_at_one F)

theorem dyadic_step {j F : PTm n}
    (ih : Γ ⊢[PRAAx] dvd (pw two j) F ⟶ le ((two + j) * F) (two * S (pw two j) F))
    (h : Γ ⊢[PRAAx] dvd (pw two (succ j)) F) :
    Γ ⊢[PRAAx] le ((two + succ j) * F) (two * S (pw two (succ j)) F) := by
  have hp := pw2_pos (Γ := Γ) j
  have hp' := pw2_pos (Γ := Γ) (succ j)
  have hdj := dvd_trans' hp hp' (dvd_of_eq' hp (w := two) (pw_succ _ _)) h
  have ihd := Prf.impE ih hdj
  have bl := block (Γ := Γ) (pw two j) F j (le_refl _)
  have eS : Γ ⊢[PRAAx] S (pw two (succ j)) F ≐ S (pw two j + pw two j) F :=
    congrAp2 (sumF hB) ((pw_succ _ _).eqTrans (by ipra_ring)) (.eqRefl _)
  have e₁ := natEq (eq_add_of_le ihd); have e₂ := natEq (eq_add_of_le bl); have e₃ := natEq eS
  refine le_of_eq_add (d := monus (two * S (pw two j) F) ((two + j) * F) +
    two * monus (S (pw two j + pw two j) F) (S (pw two j) F + pw two j * quo F (pw two (succ j)))) ?_
  ipra_lc 2 * e₃ + e₁ + 2 * e₂ - natEq (eq_of_dvd' hp' h) -
    Groth.ι (IPRA.Q.mk _ (quo F (pw two (succ j)))) * natEq (pw_succ two j)

/-- Variables: `0 = j`, `1 = F`. -/
private abbrev dyadicF : Fm PTm 2 :=
  dvd (pw two (var 0)) (var 1) ⟶ le ((two + var 0) * var 1) (two * S (pw two (var 0)) (var 1))

private theorem dyadic₀ : ([] : List (Fm PTm 2)) ⊢[PRAAx] dyadicF := by
  ipra_ind (⟨trivial, le_QF _ _⟩) [subst_le, subst_ap2]
  · refine .impI (le_congr ?_ (congrMul (.eqRefl _) (S_one _)).eqSymm (le_refl _))
    ipra_ring
  · exact .impI (dyadic_step Prf.hyp1 Prf.hyp0)

theorem dyadic {j F : PTm n} (h : Γ ⊢[PRAAx] dvd (pw two j) F) :
    Γ ⊢[PRAAx] le ((two + j) * F) (two * S (pw two j) F) := by
  have i := inst (Γ := Γ) dyadic₀ (![j, F] : Fin 2 → PTm n)
  simp at i
  exact Prf.impE i h

/-- `lem:dyadic`: `(1 + t) N! ≤ ∑_{m=1}^{N} N!/m` for `N = 2^{2t}`. -/
theorem harmonic_dyadic (t : PTm n) :
    Γ ⊢[PRAAx] le ((one + t) * fact (pw two (two * t))) (S (pw two (two * t)) (fact (pw two (two * t)))) := by
  have hp := pw2_pos (Γ := Γ) (two * t)
  have hd : Γ ⊢[PRAAx] dvd (pw two (two * t)) (fact (pw two (two * t))) :=
    dvd_congr_left hp.eqSymm (dvd_fact (d' := pred (pw two (two * t))) (le_congr hp (.eqRefl _) (le_refl _)))
  refine Common.mul_cancel_le (c := two) (le_succ_self one) ?_
  exact le_congr (by ipra_ring) (.eqRefl _) (dyadic hd)

/-- `lem:dyadic`, variable `0 = t`. -/
abbrev dyadicFormula : Fm PTm 1 :=
  le ((one + var 0) * fact (pw two (two * var 0))) (S (pw two (two * var 0)) (fact (pw two (two * var 0))))

theorem harmonic_dyadic_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1 dyadicFormula :=
  closeUniv 1 (harmonic_dyadic _)

end LeanProofs.IPRA.AnalyticNumberTheory.Harmonic

export_ipra AnalyticNumberTheory.Harmonic (inst2_h quo_anti)
