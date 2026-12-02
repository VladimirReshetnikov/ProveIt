import IPRADerivations.AnalyticNumberTheory.Harmonic
import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.SumSplit
import IPRADerivations.Core.OrderCertificates

/-!
# Dyadic bounds for harmonic numbers

Packets: `diophantine-number-theory/hurwitz_khinchin_ipra`, `khinchin.tex` (K6):
"`Σ_{d=2}^{2^k} 1/d ≤ k` ... the second splits the sum into the `k` blocks `(2^{j−1}, 2^j]`, each of
sum at most one"; the same bound is the upper half of `AnalyticNumberTheory/Harmonic` (the lower
bound `lem:dyadic`).

With `S(N, F) = Σ_{i<N} ⌊F/(i+1)⌋` (`Harmonic.S`):

* `block_up`: `S(M + d, F) ≤ S(M, F) + d ⌊F/(M+1)⌋` for all `M, d` (each new quotient has a
  denominator `≥ M + 1`);
* `block_lower`: the last denominator bounds each quotient in the tail from below;
* `scaled_dyadic_bounds`: the upper and lower bounds along the same sequence `M · 2^j`;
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

/-- The last denominator bounds every term in the tail from below. -/
theorem block_lower {a b : PTm n} (F : PTm n) (hab : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (monus b a * quo F b + S a F) (S b F) := by
  have split := (congrAp2 (sumF hB) (eq_add_of_le hab) (.eqRefl F)).eqTrans (sum_split hB a (monus b a) F)
  have htail := uniform_bound_le_sum (Γ := Γ) (offB hB) (N := monus b a) (x := pairT a F) (L := quo F b)
    (.allI (.impI (by
      rw [show Syn.shift (pairT a F) = pairT (Syn.shift a) (Syn.shift F) by simp [Syn.shift],
        show Syn.shift (quo F b) = quo (Syn.shift F) (Syn.shift b) by simp [Syn.shift]]
      let Δ := lt (var 0) (Syn.shift (monus b a)) :: Γ.map Fm.shift
      have hi : Δ ⊢[PRAAx] lt (var 0) (monus (Syn.shift b) (Syn.shift a)) := by
        rw [← show Syn.shift (monus b a) = monus (Syn.shift b) (Syn.shift a) by simp [Syn.shift]]
        exact Prf.hyp0
      have hb := eq_add_of_le (Γ := Δ) (Order.shift_le hab).wk
      have hindex : Δ ⊢[PRAAx] le (succ (Syn.shift a + var 0)) (Syn.shift b) := by
        ipra_le sl hi with natEq hb
      exact le_congr (.eqRefl _) (tail_at _ _ _).eqSymm (quo_anti (Common.succ_pos _) hindex))))
  ipra_le sl htail with natEq split

/-! ## The dyadic induction -/

def dyInv (k F : PTm n) : Fm PTm n := le (S (pw two k) F) (succ k * F)

ipra_subst dyInv [subst_ap2]

/-- `2^k ⌊F/(2^k + 1)⌋ ≤ F`. -/
theorem block_le {Γ : List (Fm PTm n)} (K F : PTm n) : Γ ⊢[PRAAx] le (K * quo F (succ K)) F := by
  exact le_trans (le_mul_mono (le_succ_self K) (le_refl _)) (Division.mul_quo_le (.eqRefl (succ K)))

/-- A harmonic tail from `K` to `2K` contributes at most one copy of the mesh. -/
theorem double_upper (K F : PTm n) : Γ ⊢[PRAAx] le (S (K + K) F) (S K F + F) :=
  le_trans (block_up K F K) (add_le_add₂ (le_refl _) (block_le K F))

/-- A doubling adds at least half the mesh after allowing for the integer remainder. -/
theorem double_lower {K : PTm n} (F : PTm n) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] le (two * S K F + F + one) (two * S (K + K) F + two * K) := by
  have sg := block_lower (Γ := Γ) F (le_add_right K K)
  have em := natEq (add_monus (Γ := Γ) K K)
  have hKK : Γ ⊢[PRAAx] le one (K + K) := le_trans hK (le_add_right K K)
  have dm := div_mod_at (Γ := Γ) (x := F) (Common.pos_of_one_le hKK)
  ipra_le 2 * sl sg + sl dm.andE₂ with 2 * 𝔞 (quo F (K + K)) * em - natEq dm.andE₁

/-- The upper and lower harmonic bounds follow by iterating the same dyadic endpoints. -/
theorem scaled_dyadic_bounds (M F m : PTm n) :
    Γ ⊢[PRAAx] le (S (M * pw two m) F) (S M F + m * F) ⋏
      (le one M ⟶ le (two * S M F + m * F) (two * S (M * pw two m) F + two * (M * pw two m))) := by
  let bound (M F j : PTm (n + 1)) := le (S (M * pw two j) F) (S M F + j * F) ⋏
    (le one M ⟶ le (two * S M F + j * F) (two * S (M * pw two j) F + two * (M * pw two j)))
  have hall : Γ ⊢[PRAAx] Fm.all (bound (Syn.shift M) (Syn.shift F) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, ⟨le_QF _ _, le_QF _ _⟩⟩) [bound, subst_le, subst_ap2]
    · have e0 : Γ ⊢[PRAAx] M * pw two zero ≐ M := by
        ipra_lc 𝔞 M * natEq (pw_zero (two : PTm n))
      have e := congrAp2 (sumF hB) e0 (.eqRefl F)
      refine .andI ?_ (.impI ?_)
      · ipra_le 0 with natEq e
      · ipra_le 2 * 𝔞 M with -2 * natEq e.wk - 2 * natEq e0.wk
    · let I := bound (Syn.shift M) (Syn.shift F) (var 0)
      let Δ := I :: Γ.map Fm.shift
      let K := Syn.shift M * pw two (var 0)
      have ih : Δ ⊢[PRAAx] I := Prf.hyp0
      have ek : Δ ⊢[PRAAx] Syn.shift M * pw two (succ (var 0)) ≐ K + K := by
        ipra_lc [K] 𝔞 (Syn.shift M) * natEq (pw_succ (Γ := Δ) two (var 0))
      have read := congrAp2 (sumF hB) ek (.eqRefl (Syn.shift F))
      refine .andI ?_ (.impI ?_)
      · have step := double_upper (Γ := Δ) K (Syn.shift F)
        ipra_le sl ih.andE₁ + sl step with natEq read
      · have hM : (le one (Syn.shift M) :: Δ) ⊢[PRAAx] le one (Syn.shift M) := Prf.hyp0
        have hK : (le one (Syn.shift M) :: Δ) ⊢[PRAAx] le one K :=
          Common.one_le_of_pos (Common.pos_mul (Common.pos_of_one_le hM) (Harmonic.pw2_pos _))
        have step := double_lower (Syn.shift F) hK
        have previous := Prf.impE ih.andE₂.wk hM
        dsimp only [K, Δ, I, bound] at previous step read ek
        ipra_le sl previous + sl step + 1 with 2 * natEq read.wk + 2 * natEq ek.wk
  have h := Prf.allE m hall
  simpa only [bound, Fm.subst_and, Fm.subst_imp, subst_le, subst_ap2, PTm.subst_add, PTm.subst_mul,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] using h

/-- `λ_M(2^m) ≤ m`: `S(M 2^m) ≤ S(M) + m F`. -/
theorem scaled_dyadic (M F m : PTm n) : Γ ⊢[PRAAx] le (S (M * pw two m) F) (S M F + m * F) :=
  (scaled_dyadic_bounds M F m).andE₁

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
