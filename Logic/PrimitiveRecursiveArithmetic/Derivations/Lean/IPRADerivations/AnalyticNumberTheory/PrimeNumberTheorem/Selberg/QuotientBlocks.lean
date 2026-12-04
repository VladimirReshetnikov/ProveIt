import IPRADerivations.AnalyticNumberTheory.Primes.Counting.PrimorialUpper
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Selberg.FourthRootSum
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mobius.MobiusFloor

/-!
# Quotient blocks

Packet: `analytic-number-theory/mertens-ipra`, `identities.tex`, Theorem `thm:floor-recurrence` ("Floor
recurrence and quotient blocks"), the block description in its proof: "For `1 ≤ q ≤ N`, the indices `a` giving
quotient `q` are exactly `q_N(q + 1) < a ≤ q_N(q)`", with `q_N(a) = ⌊N/a⌋`; and the count of the blocks used in
`computation.tex` ("at most `2⌊√N⌋` blocks").

* `mul_le_of_le_quo`: `t ≤ ⌊F/d⌋` gives `d t ≤ F` (the converse is `SumReindex.le_quo_of_mul_le`);
* **`block_of_quo`**: `⌊N/a⌋ = q` gives `⌊N/(q + 1)⌋ < a ≤ ⌊N/q⌋`, for `a, q ≥ 1`;
* **`quo_of_block`**: conversely `⌊N/(q + 1)⌋ < a ≤ ⌊N/q⌋` gives `⌊N/a⌋ = q`;
* `chB`, `Dc`: the bit `[⌊N/(i + 1)⌋ ≠ ⌊N/(i + 2)⌋]` and the number of changes among the first indices;
* `step_le`, `tele`: `D(x + 1) + ⌊N/(x + 2)⌋ ≤ D(x) + ⌊N/(x + 1)⌋` (a change lowers the quotient by at least
  one), hence `D(s + k) + ⌊N/(s + k + 1)⌋ ≤ D(s) + ⌊N/(s + 1)⌋`;
* **`block_count`**: the quotient `⌊N/a⌋`, `1 ≤ a ≤ N + 1`, changes at most `2⌊√N⌋` times: at most `⌊√N⌋`
  times for `a ≤ ⌊√N⌋`, and afterwards it is at most `⌊√N⌋` and nonincreasing.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.QuotientBlocks

open_ipra exports
open LeanProofs.IPRA.Analysis.PowerSums (sum_le)
open LeanProofs.IPRA.AnalyticNumberTheory.SumPhi (sum_ones)
open LeanProofs.IPRA.AnalyticNumberTheory.DivisorHyperbola (row_short)
open LeanProofs.IPRA.Signum (sg sg_zero sg_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## The block of a quotient -/

/-- `t ≤ ⌊F/d⌋` gives `d t ≤ F`. -/
theorem mul_le_of_le_quo {d t F : PTm n} (hd : Γ ⊢[PRAAx] d ≐ succ (pred d))
    (h : Γ ⊢[PRAAx] le t (quo F d)) : Γ ⊢[PRAAx] le (d * t) F :=
  Division.mul_le_of_le_quo hd h

theorem comm_le {a q N : PTm n} (h : Γ ⊢[PRAAx] le (a * q) N) : Γ ⊢[PRAAx] le (q * a) N :=
  le_congr (mul_comm a q) (.eqRefl _) h

alias succ_pos := Common.succ_pos

/-- **The block of the quotient `q`**: `⌊N/a⌋ = q` gives `⌊N/(q + 1)⌋ < a ≤ ⌊N/q⌋`. -/
theorem block_of_quo {a q N : PTm n} (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (e : Γ ⊢[PRAAx] quo N a ≐ q) : Γ ⊢[PRAAx] lt (quo N (succ q)) a ⋏ le a (quo N q) := by
  have lo := le_congr (congrMul (.eqRefl a) e) (.eqRefl _) (Division.mul_quo_le ha)
  have hi := lt_congr (.eqRefl _) (congrMul (.eqRefl a) (congrSucc e)) (Division.lt_mul_succ_quo ha)
  exact .andI
    (Division.quo_lt_of_lt_mul (.eqRefl (succ q)) (lt_congr (.eqRefl _) (mul_comm _ _) hi))
    (Division.le_quo_of_mul_le hq (comm_le lo))

/-- **Conversely**: `⌊N/(q + 1)⌋ < a ≤ ⌊N/q⌋` gives `⌊N/a⌋ = q`. -/
theorem quo_of_block {a q N : PTm n} (ha : Γ ⊢[PRAAx] a ≐ succ (pred a)) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (h1 : Γ ⊢[PRAAx] lt (quo N (succ q)) a) (h2 : Γ ⊢[PRAAx] le a (quo N q)) : Γ ⊢[PRAAx] quo N a ≐ q := by
  have lo := Division.le_quo_of_mul_le ha (comm_le (mul_le_of_le_quo hq h2))
  have hi := Division.lt_mul_of_quo_lt (.eqRefl (succ q)) h1
  exact le_antisymm
    (Order.le_of_lt_succ (Division.quo_lt_of_lt_mul ha (lt_congr (.eqRefl _) (mul_comm _ _) hi))) lo

/-! ## The number of blocks -/

/-- `[⌊N/(i + 1)⌋ ≠ ⌊N/(i + 2)⌋]`, over `0 = i`, `1 = N`. -/
abbrev chB : PTm 2 := sg (monus (quo (var 1) (succ (var 0))) (quo (var 1) (succ (succ (var 0)))))

theorem inst2_chB (i N : PTm n) :
    inst2 chB i N = sg (monus (quo N (succ i)) (quo N (succ (succ i)))) := by
  ipra_ind_simp [inst2, subst_ap2, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The number of changes among the indices `i < x`. -/
abbrev Dc (x N : PTm n) : PTm n := ap2 (sumF chB) x N

theorem bit_alg {A B p : PTm n} (e : Γ ⊢[PRAAx] A ≐ B + succ p) : Γ ⊢[PRAAx] A ≐ (one + B) + p := by
  ipra_lc natEq e

/-- `[A ≠ B] + B ≤ A` for `B ≤ A`. -/
theorem bit_le {A B : PTm n} (h : Γ ⊢[PRAAx] le B A) : Γ ⊢[PRAAx] le (sg (monus A B) + B) A := by
  let d := monus A B
  have small : Γ ⊢[PRAAx] le (sg d) d :=
    .orE (zero_or_succ d)
      (le_congr ((congrSg Prf.hyp0).eqTrans sg_zero).eqSymm Prf.hyp0.eqSymm (le_refl zero))
      (le_trans (Common.sg_le_one _) (Common.one_le_of_pos Prf.hyp0))
  exact le_congr (.eqRefl _) ((add_comm _ _).eqTrans (eq_add_of_le h).eqSymm) (add_le_add₂ small (le_refl B))

private theorem quotient_change_le (i N : PTm n) : Γ ⊢[PRAAx]
    le (inst2 chB i N + quo N (succ (succ i))) (quo N (succ i)) := by
  rw [inst2_chB]
  exact bit_le (quo_anti (succ_pos i) (le_succ_self (succ i)))

/-- A change lowers the quotient: `D(x + 1) + ⌊N/(x + 2)⌋ ≤ D(x) + ⌊N/(x + 1)⌋`. -/
theorem step_le (x N : PTm n) :
    Γ ⊢[PRAAx] le (Dc (succ x) N + quo N (succ (succ x))) (Dc x N + quo N (succ x)) := by
  ipra_le sl (quotient_change_le (Γ := Γ) x N) with -natEq (sum_succ' (Γ := Γ) chB x N)

/-- Variables: `0 = k`, `1 = s`, `2 = N`. -/
abbrev teleF : Fm PTm 3 :=
  le (ap2 (sumF chB) (var 1 + var 0) (var 2) + quo (var 2) (succ (var 1 + var 0)))
    (ap2 (sumF chB) (var 1) (var 2) + quo (var 2) (succ (var 1)))

theorem tele_congr {x x' s N : PTm n} (e : Γ ⊢[PRAAx] x ≐ x')
    (h : Γ ⊢[PRAAx] le (Dc x N + quo N (succ x)) (Dc s N + quo N (succ s))) :
    Γ ⊢[PRAAx] le (Dc x' N + quo N (succ x')) (Dc s N + quo N (succ s)) :=
  le_congr (congrAdd (congrAp2 (sumF chB) e (.eqRefl _)) (congrAp2 quoF (.eqRefl _) (congrSucc e))) (.eqRefl _) h

private abbrev quotientBody : PTm 2 := quo (var 1) (succ (var 0))

private theorem quotient_at (i s N : PTm n) :
    Γ ⊢[PRAAx] inst2 (offB quotientBody) i (pairT s N) ≐ quo N (succ (s + i)) :=
  by simpa [quotientBody, inst2] using (inst2_offB_pair (Γ := Γ) quotientBody i s N)

/-- `D(s + k) + ⌊N/(s + k + 1)⌋ ≤ D(s) + ⌊N/(s + 1)⌋`. -/
theorem tele (k s N : PTm n) :
    Γ ⊢[PRAAx] le (Dc (s + k) N + quo N (succ (s + k))) (Dc s N + quo N (succ s)) := by
  have suffix := sum_le_of_decrease (Γ := Γ) (offB chB) (offB quotientBody) k (pairT s N) (.allI (.impI (by
    rw [shift_pairT]
    refine le_congr (congrAdd (inst2_offB_pair chB _ _ _) ?_).eqSymm
      (quotient_at _ _ _).eqSymm (quotient_change_le _ _)
    exact (quotient_at _ _ _).eqTrans (congrAp2 quoF (.eqRefl _) (congrSucc (add_succ _ _))))))
  have first := (quotient_at (Γ := Γ) zero s N).eqTrans (congrAp2 quoF (.eqRefl _) (congrSucc (add_zero _)))
  ipra_le sl suffix with natEq (sum_split (Γ := Γ) chB s k N) -
    natEq (quotient_at (Γ := Γ) k s N) + natEq first

theorem tele_open : ([] : List (Fm PTm 3)) ⊢[PRAAx] teleF :=
  tele (var 0) (var 1) (var 2)

theorem sq_succ (s : PTm n) : Γ ⊢[PRAAx] (s + one) * (s + one) ≐ succ s * succ s := by
  ipra_ring

/-- The first `s` indices contribute at most `s` changes. -/
theorem Dc_le (s N : PTm n) : Γ ⊢[PRAAx] le (Dc s N) s := by
  refine le_congr (.eqRefl _) (sum_ones s N) (sum_le chB one N s (.allI (.impI ?_)))
  rw [inst2_chB, inst2_oneB]
  exact sg_le1 _

/-- **The number of quotient blocks**: `⌊N/a⌋`, `1 ≤ a ≤ N + 1`, changes at most `2⌊√N⌋` times. -/
theorem block_count (N : PTm n) : Γ ⊢[PRAAx] le (Dc N N) (two * isqrt N) := by
  have hs : Γ ⊢[PRAAx] le (isqrt N) N := isqrt_le_self N
  have t := tele_congr (eq_add_of_le hs).eqSymm (tele (Γ := Γ) (monus N (isqrt N)) (isqrt N) N)
  have hD := Dc_le (Γ := Γ) (isqrt N) N
  have hq : Γ ⊢[PRAAx] le (quo N (succ (isqrt N))) (isqrt N) :=
    row_short (le_refl (isqrt N)) (lt_congr (.eqRefl _) (sq_succ _) (lt_isqrt_succ_sq N))
  ipra_le sl t + sl hD + sl hq + 𝔞 (quo N (succ N))

end LeanProofs.IPRA.AnalyticNumberTheory.QuotientBlocks
