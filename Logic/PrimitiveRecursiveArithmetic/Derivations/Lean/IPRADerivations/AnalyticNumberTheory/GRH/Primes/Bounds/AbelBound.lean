import IPRADerivations.Core.SumOrder
import IPRADerivations.Core.Telescoping
import IPRADerivations.Foundations.EigenvalueBound
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Selberg.AbelParts
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Selberg.AbsDiff

/-!
# GRH in iPRA, step 65: Abel's inequality for signed coefficients and antitone weights

The evaluator's truncation error (`grh_ipra_translation`, `disks.tex`, `dsk:group-evaluator`) is bounded by partial
summation: if the partial sums of a signed sequence `a = a⁺ − a⁻` are bounded by `K` in absolute value and the
weights `g ≥ 0` are antitone, then `|Σ a(n) g(n)| ≤ K · g(first index)`. This module derives that inequality from
the library identity `AnalyticNumberTheory/PrimeNumberTheorem/Selberg/AbelParts.abel_parts`.

**Index convention** (that of `abel_parts`): bodies `a`, `g` read `(n, y)` (`0 = n`, `1 = y`); the sums run over
`0 ≤ n ≤ N`, i.e. `Σ_{n<N+1}` (`ap2 (sumF _) (succ N) y`); `A(n) = Σ_{k≤n} a(k) = ap2 (sumF a) (succ n) y`; the first
index is `0`. "Antitone up to `N`" is the hypothesis, in the bounded `Fm.all` shape of `Core/BoundedSums`,

  `∀ n < N + 1, g(n + 1) ≤ g(n)`   (`Fm.all (lt (var 0) (Syn.shift (succ N)) ⟶ le g(var 0 + 1) g(var 0))`).

**Results.** With the bodies `agB a g = a g` and `dnB a g = A(n)(g(n) ∸ g(n+1))` of `AbelParts`, and
`abTB g = g(n) ∸ g(n+1)`:

1. `abel_antitone`: the increments `g(n+1) ∸ g(n)` vanish, so `abel_parts` becomes
   `Σ_{n≤N} a g = A(N) g(N+1) + Σ_{n≤N} A(n)(g(n) ∸ g(n+1))`;
3. `telescope_antitone`: `Σ_{n<M} (g(n) ∸ g(n+1)) + g(M) = g(0)` for `g` antitone below `M`;
   `abel_bound` (the main result): if moreover `|A⁺(n) − A⁻(n)| ≤ K` for every `n ≤ N`, then
   `|Σ_{n≤N} a⁺ g − Σ_{n≤N} a⁻ g| ≤ K · g(0)`;
2. `abel_signed`: target 1 for `a⁺` and `a⁻` side by side, as one natural equation.

The antitone identity sums the pointwise decomposition of `g(n)` into `g(n+1)` and the
nonnegative difference, then applies `Core/Telescoping.tele_nat`.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff (absd absd_add absd_scale_eq absd_sum adB inst2_adB)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Arithmetic helpers -/

theorem abel_absd_congr {a a' b b' : PTm k} (h₁ : Γ ⊢[PRAAx] a ≐ a') (h₂ : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] absd a b ≐ absd a' b' :=
  AbsDiff.absd_congr h₁ h₂

/-- `|A − B| ≤ K` gives `|A d − B d| ≤ K d`. -/
theorem abel_absd_mul_le {A B d K : PTm k} (h : Γ ⊢[PRAAx] le (absd A B) K) :
    Γ ⊢[PRAAx] le (absd (A * d) (B * d)) (K * d) := by
  have e := (abel_absd_congr (mul_comm A d) (mul_comm B d)).eqTrans (absd_scale_eq (Γ := Γ) d A B)
  exact le_congr e.eqSymm (mul_comm d K) (mul_le_mul_left d h)

/-- If `f(i, x) ≤ K h(i, y)` for `i < N`, then `Σ_{i<N} f(i, x) ≤ K Σ_{i<N} h(i, y)`. -/
theorem abel_sum_le_scale (f h : PTm 2) (x y K N : PTm k)
    (hf : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 f (var 0) (Syn.shift x)) (Syn.shift K * inst2 h (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] le (ap2 (sumF f) N x) (K * ap2 (sumF h) N y) := by
  refine le_congr (.eqRefl _) (Foundations.EigenvalueBound.sum_scale h N K y) ?_
  refine sum_le_params f (Foundations.EigenvalueBound.mB h) x (pairT K y) N (.allI (.impI ?_))
  rw [shift_pairT]
  exact le_congr (.eqRefl _)
    (Foundations.EigenvalueBound.mB_at h (var 0) (Syn.shift K) (Syn.shift y)).eqSymm
    (.impE hf.allOpen.wk Prf.hyp0)

/-! ## Target 1: antitone weights -/

/-- Target 1 (`abel_parts` for antitone weights): if `g(n+1) ≤ g(n)` for `n ≤ N`, then
`Σ_{n≤N} a(n) g(n) = A(N) g(N+1) + Σ_{n≤N} A(n)(g(n) ∸ g(n+1))`. -/
theorem abel_antitone (a g : PTm 2) (N y : PTm k)
    (hg : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ N)) ⟶
      le (inst2 g (succ (var 0)) (Syn.shift y)) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] ap2 (sumF (AbelParts.agB a g)) (succ N) y ≐
      ap2 (sumF a) (succ N) y * inst2 g (succ N) y + ap2 (sumF (AbelParts.dnB a g)) (succ N) y := by
  have hz : Γ ⊢[PRAAx] ap2 (sumF (AbelParts.upB a g)) (succ N) y ≐ zero := by
    refine sum_zero_of_bounded (AbelParts.upB a g) y (succ N) (.allI (.impI ?_))
    rw [AbelParts.inst2_upB]
    have hm : (lt (var 0) (Syn.shift (succ N)) :: Γ.map Fm.shift) ⊢[PRAAx]
        monus (inst2 g (succ (var 0)) (Syn.shift y)) (inst2 g (var 0) (Syn.shift y)) ≐ zero :=
      .impE hg.allOpen.wk Prf.hyp0
    exact mul_eq_zero_of_right hm
  exact ((congrAdd (.eqRefl _) hz).eqTrans (add_zero _)).eqSymm.eqTrans
    (AbelParts.abel_parts a g N y)

/-! ## Target 3: Abel's inequality -/

/-- The increment `g(n) ∸ g(n+1)`. -/
def abTB (g : PTm 2) : PTm 2 := monus g (Syn.subst ![succ (var 0), var 1] g)

theorem inst2_abTB (g : PTm 2) (i y : PTm k) :
    inst2 (abTB g) i y = monus (inst2 g i y) (inst2 g (succ i) y) := by
  rw [← AbelParts.inst2_g1 g i y]
  simp only [abTB, inst2, PTm.subst_monus]

/-- Telescoping for antitone weights: if `g(n+1) ≤ g(n)` for `n < M`, then
`Σ_{n<M} (g(n) ∸ g(n+1)) + g(M) = g(0)`. -/
theorem telescope_antitone (g : PTm 2) (M y : PTm k)
    (hg : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      le (inst2 g (succ (var 0)) (Syn.shift y)) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] ap2 (sumF (abTB g)) M y + inst2 g M y ≐ inst2 g zero y := by
  have split : Γ ⊢[PRAAx] ap2 (sumF g) M y ≐
      ap2 (sumF (shiftBody g)) M y + ap2 (sumF (abTB g)) M y := by
    refine (sum_congr_bounded g (addBody (shiftBody g) (abTB g)) y y M
      (.allI (.impI ?_))).eqTrans (sum_add _ _ _ _)
    rw [inst2_addBody, inst2_abTB, inst2_shiftBody]
    exact eq_add_of_le (.impE hg.allOpen.wk Prf.hyp0)
  exact add_left_cancel (a := ap2 (sumF (shiftBody g)) M y) ((add_assoc _ _ _).eqSymm.eqTrans
    ((congrAdd split (.eqRefl _)).eqSymm.eqTrans (tele_nat g M y).eqSymm))

/-- Target 3 (Abel's inequality): for coefficient bodies `a⁺`, `a⁻` and a weight body `g` antitone up to `N`, if
`|A⁺(n) − A⁻(n)| ≤ K` for every `n ≤ N`, then `|Σ_{n≤N} a⁺(n) g(n) − Σ_{n≤N} a⁻(n) g(n)| ≤ K · g(0)`. -/
theorem abel_bound (ap am g : PTm 2) (N y K : PTm k)
    (hg : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ N)) ⟶
      le (inst2 g (succ (var 0)) (Syn.shift y)) (inst2 g (var 0) (Syn.shift y))))
    (hK : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ N)) ⟶
      le (absd (ap2 (sumF ap) (succ (var 0)) (Syn.shift y)) (ap2 (sumF am) (succ (var 0)) (Syn.shift y)))
        (Syn.shift K))) :
    Γ ⊢[PRAAx] le (absd (ap2 (sumF (AbelParts.agB ap g)) (succ N) y) (ap2 (sumF (AbelParts.agB am g)) (succ N) y))
      (K * inst2 g zero y) := by
  -- the two Abel identities
  have ep := abel_antitone ap g N y hg
  have em := abel_antitone am g N y hg
  -- the boundary term
  have hN : Γ ⊢[PRAAx] le (absd (ap2 (sumF ap) (succ N) y) (ap2 (sumF am) (succ N) y)) K := by
    have t := Prf.allE N hK
    first
    | (simp only [Fm.subst_imp, subst_lt, subst_le, absd, PTm.subst_add, PTm.subst_monus, subst_ap2,
        ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at t
       exact .impE t (le_refl (succ N)))
    | (simp at t
       exact .impE t (le_refl (succ N)))
  have hb : Γ ⊢[PRAAx] le (absd (ap2 (sumF ap) (succ N) y * inst2 g (succ N) y)
      (ap2 (sumF am) (succ N) y * inst2 g (succ N) y)) (K * inst2 g (succ N) y) :=
    abel_absd_mul_le hN
  -- the sum term
  have hpt : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ N)) ⟶
      le (inst2 (adB (AbelParts.dnB ap g) (AbelParts.dnB am g)) (var 0) (Syn.shift y))
        (Syn.shift K * inst2 (abTB g) (var 0) (Syn.shift y))) := by
    refine .allI (.impI ?_)
    rw [inst2_adB, AbelParts.inst2_dnB, AbelParts.inst2_dnB, inst2_abTB]
    exact abel_absd_mul_le (.impE hK.allOpen.wk Prf.hyp0)
  have hs : Γ ⊢[PRAAx] le (absd (ap2 (sumF (AbelParts.dnB ap g)) (succ N) y) (ap2 (sumF (AbelParts.dnB am g)) (succ N) y))
      (K * ap2 (sumF (abTB g)) (succ N) y) :=
    le_trans (absd_sum (AbelParts.dnB ap g) (AbelParts.dnB am g) (succ N) y)
      (abel_sum_le_scale (adB (AbelParts.dnB ap g) (AbelParts.dnB am g)) (abTB g) y y K (succ N) hpt)
  -- the triangle inequality and the telescoping
  have h₁ : Γ ⊢[PRAAx] le
      (absd (ap2 (sumF (AbelParts.agB ap g)) (succ N) y) (ap2 (sumF (AbelParts.agB am g)) (succ N) y))
      (absd (ap2 (sumF ap) (succ N) y * inst2 g (succ N) y) (ap2 (sumF am) (succ N) y * inst2 g (succ N) y) +
        absd (ap2 (sumF (AbelParts.dnB ap g)) (succ N) y) (ap2 (sumF (AbelParts.dnB am g)) (succ N) y)) :=
    le_congr (abel_absd_congr ep em).eqSymm (.eqRefl _)
      (absd_add (ap2 (sumF ap) (succ N) y * inst2 g (succ N) y) (ap2 (sumF (AbelParts.dnB ap g)) (succ N) y)
        (ap2 (sumF am) (succ N) y * inst2 g (succ N) y) (ap2 (sumF (AbelParts.dnB am g)) (succ N) y))
  have tel := telescope_antitone g (succ N) y hg
  have eK : Γ ⊢[PRAAx] K * inst2 g (succ N) y + K * ap2 (sumF (abTB g)) (succ N) y ≐ K * inst2 g zero y := by
    exact (mul_add K _ _).eqSymm.eqTrans (congrMul (.eqRefl _) ((add_comm _ _).eqTrans tel))
  exact le_congr (.eqRefl _) eK (le_trans h₁ (add_le_add₂ hb hs))

/-! ## Target 2: the signed identity -/

/-- Target 2: the identities of target 1 for `a⁺` and `a⁻`, side by side:
`S⁺ + [A⁻(N) g(N+1) + Σ A⁻(n)(g(n) ∸ g(n+1))] = S⁻ + [A⁺(N) g(N+1) + Σ A⁺(n)(g(n) ∸ g(n+1))]`. -/
theorem abel_signed (ap am g : PTm 2) (N y : PTm k)
    (hg : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ N)) ⟶
      le (inst2 g (succ (var 0)) (Syn.shift y)) (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] ap2 (sumF (AbelParts.agB ap g)) (succ N) y +
        (ap2 (sumF am) (succ N) y * inst2 g (succ N) y + ap2 (sumF (AbelParts.dnB am g)) (succ N) y) ≐
      ap2 (sumF (AbelParts.agB am g)) (succ N) y +
        (ap2 (sumF ap) (succ N) y * inst2 g (succ N) y + ap2 (sumF (AbelParts.dnB ap g)) (succ N) y) := by
  have ep := abel_antitone ap g N y hg
  have em := abel_antitone am g N y hg
  exact (congrAdd ep (.eqRefl _)).eqTrans ((add_comm _ _).eqTrans (congrAdd em.eqSymm (.eqRefl _)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
