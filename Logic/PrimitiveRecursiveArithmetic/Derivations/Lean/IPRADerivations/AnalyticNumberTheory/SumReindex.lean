import IPRADerivations.AnalyticNumberTheory.PowerCleared
import IPRADerivations.Core.SumSplit

/-!
# Summing over multiples

Reusable tools for the Euler-product comparison of `prime_reciprocal_ipra_2026-11-15`
(Lemma `lem:euler-domination`):

* `sum_le_bound`: `a ≤ b → ∑_{i<a} f(i) ≤ ∑_{i<b} f(i)`;
* `le_quo_of_mul_le`: `k t ≤ F → t ≤ ⌊F/k⌋` for `k ≥ 1`;
* `reindex_eq`: `∑_{m<N} [p ∣ m] h(m/p) = ∑_{k<c(N)} h(k)`, where `c(N) = #{m < N : p ∣ m}`;
* `reindex_le`: `∑_{m<N} [p ∣ m] h(m/p) ≤ ∑_{k<N} h(k)` — the multiples `kp` of `p` below `N` are
  sent injectively to `k`.

The reindexed body `riB h` reads its parameter as the pair `⟨p, x⟩`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.SumReindex

open_ipra exports
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime
open LeanProofs.IPRA.AnalyticNumberTheory.Euler (congrEqb)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (mulBody inst2_mul count_multiples)
open LeanProofs.IPRA.AnalyticNumberTheory.SumPhi (sum_ones)
open LeanProofs.IPRA.Analysis.PowerSums (sum_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Monotonicity in the bound -/

/-- `a ≤ b → ∑_{i<a} f(i, x) ≤ ∑_{i<b} f(i, x)`. -/
theorem sum_le_bound (f : PTm 2) {a b x : PTm n} (h : Γ ⊢[PRAAx] le a b) :
    Γ ⊢[PRAAx] le (ap2 (sumF f) a x) (ap2 (sumF f) b x) :=
  le_of_eq_add ((congrAp2 (sumF f) (eq_add_of_le h) (.eqRefl _)).eqTrans
    (sum_split f a (monus b a) x))

/-! ## A floor bound -/

/-- `k t ≤ F → t ≤ ⌊F/k⌋` for `k ≥ 1`. -/
theorem le_quo_of_mul_le {k t F : PTm n} (hk : Γ ⊢[PRAAx] k ≐ succ (pred k)) (h : Γ ⊢[PRAAx] le (k * t) F) :
    Γ ⊢[PRAAx] le t (quo F k) :=
  Division.le_quo_of_mul_le hk h

/-! ## Reindexing the multiples of `p` -/

/-- `[fst y ∣ m] · h(m / fst y, snd y)`. -/
def riB (h : PTm 2) : PTm 2 :=
  eqb (rem (var 0) (fstT (var 1))) zero * Syn.subst ![quo (var 0) (fstT (var 1)), sndT (var 1)] h

theorem inst2_riB (h : PTm 2) (m y : PTm n) :
    inst2 (riB h) m y = eqb (rem m (fstT y)) zero * inst2 h (quo m (fstT y)) (sndT y) := by
  simp only [inst2, riB, PTm.subst_mul, Syn.subst_subst]
  congr 1
  · simp
  · congr 1; funext j; fin_cases j <;> simp

/-- The number of multiples of `p` below `N`. -/
abbrev cM (N p : PTm n) : PTm n := ap2 (sumF mulBody) N p

theorem cM_le (N p : PTm n) : Γ ⊢[PRAAx] le (cM N p) N := by
  refine le_congr (.eqRefl _) (sum_ones N p) (sum_le mulBody one p N (.allI (.impI ?_)))
  have e : inst2 (one : PTm 2) (var 0 : PTm (n + 1)) (Syn.shift p) = one := by simp [inst2]
  rw [inst2_mul, e]
  exact eqb_le_one _ _

/-- `∑_{m<N} [p ∣ m] h(m/p, x) = ∑_{k<c(N)} h(k, x)`. -/
theorem reindex_eq (h : PTm 2) {p x : PTm n} (N : PTm n) (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) :
    Γ ⊢[PRAAx] ap2 (sumF (riB h)) N (pairT p x) ≐ ap2 (sumF h) (cM N p) x := by
  refine (SumPhi.sum2_eq_sum (riB h) N p (pairT p x)).eqSymm.eqTrans ?_
  refine .eqTrans (sum2_congr_bounded _ (GcdFiber.rB h) _ _ p x N (.allI (.impI ?_)))
    ((GcdFiber.reindex h hp).eqTrans (congrAp2 (sumF h) (count_multiples hp).eqSymm (.eqRefl _)))
  have shift_params : Syn.shift (pairT p x) = pairT (Syn.shift p) (Syn.shift x) := by simp [Syn.shift]
  rw [inst3_ignore_parameter, inst2_riB, GcdFiber.inst3_rB, shift_params]
  exact congrMul (congrEqb (congrAp2 remF (.eqRefl _) (fst_pair _ _)) (.eqRefl _))
    (congrInst2 h (congrAp2 quoF (.eqRefl _) (fst_pair _ _)) (snd_pair _ _))

set_option linter.unusedVariables false in
/-- The successor case of reindexing, with the induction hypothesis retained in the interface. -/
theorem reindex_step (h : PTm 2) {p N x : PTm n} (hp : Γ ⊢[PRAAx] p ≐ succ (pred p))
    (ih : Γ ⊢[PRAAx] ap2 (sumF (riB h)) N (pairT p x) ≐ ap2 (sumF h) (cM N p) x) :
    Γ ⊢[PRAAx] ap2 (sumF (riB h)) (succ N) (pairT p x) ≐ ap2 (sumF h) (cM (succ N) p) x :=
  reindex_eq h (succ N) hp

/-- `∑_{m<N} [p ∣ m] h(m/p, x) ≤ ∑_{k<N} h(k, x)`. -/
theorem reindex_le (h : PTm 2) {p x : PTm n} (N : PTm n) (hp : Γ ⊢[PRAAx] p ≐ succ (pred p)) :
    Γ ⊢[PRAAx] le (ap2 (sumF (riB h)) N (pairT p x)) (ap2 (sumF h) N x) :=
  le_congr (reindex_eq h N hp).eqSymm (.eqRefl _) (sum_le_bound h (cM_le N p))

end LeanProofs.IPRA.AnalyticNumberTheory.SumReindex

export_ipra AnalyticNumberTheory.SumReindex (inst2_riB le_quo_of_mul_le reindex_eq reindex_le sum_le_bound)
