import IPRADerivations.AnalyticNumberTheory.Harmonic
import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.SumSplit
import IPRADerivations.Core.OrderCertificates

/-!
# The dyadic upper bound for harmonic numbers

Packets: `diophantine-number-theory/hurwitz_khinchin_ipra`, `khinchin.tex` (K6):
"`Σ_{d=2}^{2^k} 1/d ≤ k` ... the second splits the sum into the `k` blocks `(2^{j−1}, 2^j]`, each of
sum at most one"; the same bound is the upper half of `AnalyticNumberTheory/Harmonic` (the lower
bound `lem:dyadic`).

With `S(N, F) = Σ_{i<N} ⌊F/(i+1)⌋` (`Harmonic.S`):

* `block_up`: `S(M + d, F) ≤ S(M, F) + d ⌊F/(M+1)⌋` for all `M, d` (each new quotient has a
  denominator `≥ M + 1`);
* `harmonic_upper`: `S(2^k, F) ≤ (k + 1) F` for all `k, F`, by induction on `k`: the block
  `2^k < m ≤ 2^{k+1}` adds at most `2^k ⌊F/(2^k + 1)⌋ ≤ F`;
* `harmonic_upper_closed` (closed sentence): with `F = N!`, `N = 2^k`, the floors are exact and this
  is `Σ_{m=1}^{N} N!/m ≤ (k + 1) N!`, that is `H_{2^k} ≤ k + 1`, equivalently
  `Σ_{d=2}^{2^k} 1/d ≤ k` (K6).
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB inst2_h quo_anti S_one)
open LeanProofs.IPRA.Analysis.Products (fact)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## One block -/

/-- `S(M + d) ≤ S(M) + d ⌊F/(M+1)⌋`. -/
def blockInv (d F M : PTm n) : Fm PTm n := le (S (M + d) F) (S M F + d * quo F (succ M))

ipra_subst blockInv [subst_ap2]

/-- The term at offset `i` in the harmonic tail after `M`. -/
theorem tail_at (i M F : PTm n) : Γ ⊢[PRAAx] inst2 (offB hB) i (pairT M F) ≐ quo F (succ (M + i)) := by
  rw [inst2_offB, inst2_h]
  exact congrAp2 quoF (snd_pair _ _) (congrSucc (congrAdd (fst_pair _ _) (.eqRefl _)))

/-- The first denominator gives an upper bound for every term in the tail. -/
theorem tail_term_upper (M i F : PTm n) : Γ ⊢[PRAAx] le (quo F (succ (M + i))) (quo F (succ M)) :=
  quo_anti (Common.succ_pos _) (by ipra_le 𝔞 i)

/-- An upper bound for the tail sum before adjoining it to the prefix. -/
theorem tail_sum_upper (M d F : PTm n) :
    Γ ⊢[PRAAx] le (ap2 (sumF (offB hB)) d (pairT M F)) (d * quo F (succ M)) := by
  refine sum_le_uniform_bound (offB hB) (.allI (.impI ?_))
  rw [show Syn.shift (pairT M F) = pairT (Syn.shift M) (Syn.shift F) by simp [Syn.shift],
    show Syn.shift (quo F (succ M)) = quo (Syn.shift F) (succ (Syn.shift M)) by simp [Syn.shift]]
  exact le_congr (tail_at _ _ _).eqSymm (.eqRefl _) (tail_term_upper _ _ _)

theorem block_up {Γ : List (Fm PTm n)} (d F M : PTm n) : Γ ⊢[PRAAx] blockInv d F M :=
  le_congr (sum_split hB M d F).eqSymm (.eqRefl _) (add_le_add₂ (le_refl _) (tail_sum_upper M d F))

/-! ## The dyadic induction -/

def dyInv (k F : PTm n) : Fm PTm n := le (S (pw two k) F) (succ k * F)

ipra_subst dyInv [subst_ap2]

/-- `2^k ⌊F/(2^k + 1)⌋ ≤ F`. -/
theorem block_le {Γ : List (Fm PTm n)} (K F : PTm n) : Γ ⊢[PRAAx] le (K * quo F (succ K)) F := by
  exact le_trans (le_mul_mono (le_succ_self K) (le_refl _)) (Division.mul_quo_le (.eqRefl (succ K)))

/-- A harmonic tail from `K` to `2K` contributes at most one copy of the mesh. -/
theorem double_upper (K F : PTm n) : Γ ⊢[PRAAx] le (S (K + K) F) (S K F + F) :=
  le_trans (block_up K F K) (add_le_add₂ (le_refl _) (block_le K F))

/-- `λ_M(2^m) ≤ m`: `S(M 2^m) ≤ S(M) + m F`. -/
theorem scaled_dyadic (M F m : PTm n) : Γ ⊢[PRAAx] le (S (M * pw two m) F) (S M F + m * F) := by
  have hall : Γ ⊢[PRAAx] Fm.all (le (S (Syn.shift M * pw two (var 0)) (Syn.shift F))
      (S (Syn.shift M) (Syn.shift F) + var 0 * Syn.shift F)) := by
    ipra_qfind (le_QF _ _) [subst_le, subst_ap2]
    · have e0 : Γ ⊢[PRAAx] M * pw two zero ≐ M := by
        ipra_lc 𝔞 M * natEq (pw_zero (two : PTm n))
      have e := natEq (congrAp2 (Γ := Γ) (sumF hB) e0 (.eqRefl F))
      ipra_le 0 with e
    · let Δ : List (Fm PTm (n + 1)) := le (S (Syn.shift M * pw two (var 0)) (Syn.shift F))
          (S (Syn.shift M) (Syn.shift F) + var 0 * Syn.shift F) :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx] le (S (Syn.shift M * pw two (var 0)) (Syn.shift F))
          (S (Syn.shift M) (Syn.shift F) + var 0 * Syn.shift F) := Prf.hyp0
      have sd := double_upper (Γ := Δ) (Syn.shift M * pw two (var 0)) (Syn.shift F)
      have ek : Δ ⊢[PRAAx] Syn.shift M * pw two (succ (var 0)) ≐
          Syn.shift M * pw two (var 0) + Syn.shift M * pw two (var 0) := by
        ipra_lc 𝔞 (Syn.shift M) * natEq (pw_succ (Γ := Δ) two (var 0))
      have e := natEq (congrAp2 (Γ := Δ) (sumF hB) ek (.eqRefl (Syn.shift F)))
      ipra_le sl ih + sl sd with e
  have h := Prf.allE m hall
  simp only [subst_le, subst_ap2, PTm.subst_add, PTm.subst_mul, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at h
  exact h


/-- `S(2^k, F) ≤ (k + 1) F`. -/
theorem harmonic_upper {Γ : List (Fm PTm n)} (k F : PTm n) : Γ ⊢[PRAAx] dyInv k F := by
  have at_one : Γ ⊢[PRAAx] S one F ≐ F :=
    (congrAp2 (sumF hB) (pw_zero two).eqSymm (.eqRefl F)).eqTrans (S_one F)
  have h := le_congr (congrAp2 (sumF hB) (one_mul (pw two k)) (.eqRefl F)) (.eqRefl _)
    (scaled_dyadic (Γ := Γ) one F k)
  ipra_le sl h with natEq at_one

/-- Variable `0 = k`: `Σ_{m=1}^{N} N!/m ≤ (k + 1) N!` for `N = 2^k`, i.e. `H_{2^k} ≤ k + 1`. -/
abbrev upperFormula : Fm PTm 1 := le (S (pw two (var 0)) (fact (pw two (var 0)))) (succ (var 0) * fact (pw two (var 0)))

/-- (K6), the harmonic half, as a closed sentence of iPRA. -/
theorem harmonic_upper_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1 upperFormula :=
  closeUniv 1 (harmonic_upper _ _)

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper
