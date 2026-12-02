import IPRADerivations.Core.SumLemmas
import IPRADerivations.Core.LinearCombination

/-!
# Splitting a finite sum at a cut point

For a body `g(i, x)`: `∑_{i<M+K} g(i, x) = ∑_{i<M} g(i, x) + ∑_{i<K} g(M + i, x)`.

The second summand needs the offset `M` as well as `x`, so its body reads the parameter as a pair
`y = ⟨M, x⟩`: `offB g (i, y) = g(fst y + i, snd y)`.

* `sum_split`: the identity above, by induction on `K`;
* `sum_split₃`: the split at two cut points;
* `sum_cut_add`, `sum_cut_at`: discard a suffix whose terms vanish.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA

open LeanProofs.ConciseIPRA
open Syn
open scoped Fm
open ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `g(fst y + i, snd y)`. -/
def offB (g : PTm 2) : PTm 2 := Syn.subst ![fstT (var 1) + var 0, sndT (var 1)] g

theorem inst2_offB (g : PTm 2) (i y : PTm n) :
    inst2 (offB g) i y = inst2 g (fstT y + i) (sndT y) := by
  simp only [inst2, offB, Syn.subst_subst]
  congr 1; funext j; fin_cases j <;> simp

/-- The offset body at an explicit pair reads the original body at the shifted index. -/
theorem inst2_offB_pair (g : PTm 2) (i M x : PTm n) :
    Γ ⊢[PRAAx] inst2 (offB g) i (pairT M x) ≐ inst2 g (M + i) x := by
  rw [inst2_offB]
  exact congrInst2 g (congrAdd (fst_pair M x) (.eqRefl i)) (snd_pair M x)

theorem split_base (g : PTm 2) (M x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF g) (M + zero) x ≐ ap2 (sumF g) M x + ap2 (sumF (offB g)) zero (pairT M x) :=
  (congrAp2 (sumF g) (add_zero M) (.eqRefl x)).eqTrans
    ((congrAdd (.eqRefl _) (sum_zero (offB g) _)).eqTrans (add_zero _)).eqSymm

theorem split_step (g : PTm 2) {M K x : PTm n}
    (ih : Γ ⊢[PRAAx] ap2 (sumF g) (M + K) x ≐ ap2 (sumF g) M x + ap2 (sumF (offB g)) K (pairT M x)) :
    Γ ⊢[PRAAx] ap2 (sumF g) (M + succ K) x ≐
      ap2 (sumF g) M x + ap2 (sumF (offB g)) (succ K) (pairT M x) := by
  have tail := (sum_succ' (Γ := Γ) (offB g) K (pairT M x)).eqTrans
    (congrAdd (.eqRefl _) (inst2_offB_pair g K M x))
  exact (congrAp2 (sumF g) (add_succ M K) (.eqRefl x)).eqTrans
    ((sum_succ' g (M + K) x).eqTrans ((congrAdd ih (.eqRefl _)).eqTrans
      ((add_assoc _ _ _).eqTrans (congrAdd (.eqRefl _) tail.eqSymm))))

/-- Variables: `0 = K` (induction), `1 = M`, `2 = x`. -/
private abbrev splitF (g : PTm 2) : Fm PTm 3 :=
  ap2 (sumF g) (var 1 + var 0) (var 2) ≐
    ap2 (sumF g) (var 1) (var 2) + ap2 (sumF (offB g)) (var 0) (pairT (var 1) (var 2))

private theorem split₀ (g : PTm 2) : ([] : List (Fm PTm 3)) ⊢[PRAAx] splitF g := by
  ipra_ind [subst_ap2, subst_pairT]
  · exact split_base g _ _
  · exact split_step g Prf.hyp0

/-- `∑_{i<M+K} g(i, x) = ∑_{i<M} g(i, x) + ∑_{i<K} g(M + i, x)`. -/
theorem sum_split (g : PTm 2) (M K x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF g) (M + K) x ≐ ap2 (sumF g) M x + ap2 (sumF (offB g)) K (pairT M x) := by
  have h := inst (Γ := Γ) (split₀ g) (![K, M, x] : Fin 3 → PTm n)
  simpa using h

/-- The split at two cut points:
`∑_{i<A+R+H} g = ∑_{i<A} g + ∑_{i<R} g(A + i) + ∑_{i<H} g(A + R + i)`. -/
theorem sum_split₃ (g : PTm 2) (A R H x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF g) (A + R + H) x ≐
      ap2 (sumF g) A x + ap2 (sumF (offB g)) R (pairT A x) + ap2 (sumF (offB g)) H (pairT (A + R) x) :=
  (sum_split g (A + R) H x).eqTrans (congrAdd (sum_split g A R x) (.eqRefl _))

/-- A suffix with zero terms does not contribute to the sum. -/
theorem sum_cut_add (g : PTm 2) (M K x : PTm n)
    (hz : Γ ⊢[PRAAx] Fm.all (inst2 g (Syn.shift M + var 0) (Syn.shift x) ≐ zero)) :
    Γ ⊢[PRAAx] ap2 (sumF g) (M + K) x ≐ ap2 (sumF g) M x := by
  refine (sum_split g M K x).eqTrans ((congrAdd (.eqRefl _) ?_).eqTrans (add_zero _))
  refine sum_zero_of_all _ _ (.allI ?_) K
  rw [show Syn.shift (pairT M x) = pairT (Syn.shift M) (Syn.shift x) by simp [Syn.shift]]
  exact (inst2_offB_pair g _ _ _).eqTrans hz.allOpen

/-- Terms vanishing from `M` on can be dropped from a sum with bound `N ≥ M`. -/
theorem sum_cut_at (g : PTm 2) {M N x : PTm n} (hMN : Γ ⊢[PRAAx] le M N)
    (hz : Γ ⊢[PRAAx] Fm.all (inst2 g (Syn.shift M + var 0) (Syn.shift x) ≐ zero)) :
    Γ ⊢[PRAAx] ap2 (sumF g) N x ≐ ap2 (sumF g) M x :=
  (congrAp2 (sumF g) (eq_add_of_le hMN) (.eqRefl x)).eqTrans (sum_cut_add g M (monus N M) x hz)

end LeanProofs.IPRA
