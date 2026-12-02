import IPRADerivations.AnalyticNumberTheory.AbelParts
import IPRADerivations.AnalyticNumberTheory.AbsDiff

/-!
# GRH in iPRA, step 65: Abel's inequality for signed coefficients and antitone weights

The evaluator's truncation error (`grh_ipra_translation`, `disks.tex`, `dsk:group-evaluator`) is bounded by partial
summation: if the partial sums of a signed sequence `a = a⁺ − a⁻` are bounded by `K` in absolute value and the
weights `g ≥ 0` are antitone, then `|Σ a(n) g(n)| ≤ K · g(first index)`. This module derives that inequality from
the library identity `AnalyticNumberTheory/AbelParts.abel_parts`.

**Index convention** (that of `abel_parts`): bodies `a`, `g` read `(n, y)` (`0 = n`, `1 = y`); the sums run over
`0 ≤ n ≤ N`, i.e. `Σ_{n<N+1}` (`ap2 (sumF _) (succ N) y`); `A(n) = Σ_{k≤n} a(k) = ap2 (sumF a) (succ n) y`; the first
index is `0`. "Antitone up to `N`" is the hypothesis, in the bounded `Fm.all` shape of `Core/BoundedSums`,

  `∀ n < N + 1, g(n + 1) ≤ g(n)`   (`Fm.all (lt (var 0) (Syn.shift (succ N)) ⟶ le g(var 0 + 1) g(var 0))`).

**Results.** With the bodies `agB a g = a g` and `dnB a g = A(n)(g(n) ∸ g(n+1))` of `AbelParts`, and
`abTB g = g(n) ∸ g(n+1)`:

1. `abel_antitone`: the increments `g(n+1) ∸ g(n)` vanish, so `abel_parts` becomes
   `Σ_{n≤N} a g = A(N) g(N+1) + Σ_{n≤N} A(n)(g(n) ∸ g(n+1))`;
3. `telescope_antitone`: `Σ_{n<M} (g(n) ∸ g(n+1)) + g(M) = g(0)` for `g` antitone below `M` (closed QF induction);
   `abel_bound` (the main result): if moreover `|A⁺(n) − A⁻(n)| ≤ K` for every `n ≤ N`, then
   `|Σ_{n≤N} a⁺ g − Σ_{n≤N} a⁻ g| ≤ K · g(0)`;
2. `abel_signed`: target 1 for `a⁺` and `a⁻` side by side, as one natural equation.

`Core/Telescoping.tele_nat` telescopes plain shifts, not truncated differences, so the antitone telescoping is
proved directly.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.AbsDiff (absd absd_add absd_scale absd_sum adB inst2_adB)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Arithmetic helpers -/

theorem abel_absd_congr {a a' b b' : PTm k} (h₁ : Γ ⊢[PRAAx] a ≐ a') (h₂ : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] absd a b ≐ absd a' b' :=
  congrAdd (congrMonus h₁ h₂) (congrMonus h₂ h₁)

/-- `|A − B| ≤ K` gives `|A d − B d| ≤ K d`. -/
theorem abel_absd_mul_le {A B d K : PTm k} (h : Γ ⊢[PRAAx] le (absd A B) K) :
    Γ ⊢[PRAAx] le (absd (A * d) (B * d)) (K * d) := by
  have s : Γ ⊢[PRAAx] le (absd (d * A) (d * B)) (d * absd A B) := absd_scale d A B
  have s' : Γ ⊢[PRAAx] le (absd (A * d) (B * d)) (d * absd A B) :=
    le_congr (abel_absd_congr (mul_comm d A) (mul_comm d B)) (.eqRefl _) s
  have t : Γ ⊢[PRAAx] le (d * absd A B) (K * d) :=
    le_congr (.eqRefl _) (mul_comm d K) (mul_le_mul_left d h)
  exact le_trans s' t

/-- The step of the antitone telescoping: `S' = S + (g₀ ∸ g₁)`, `g₁ ≤ g₀`, `S + g₀ = G` give `S' + g₁ = G`. -/
theorem abel_tele_step {S S' G g₀ g₁ : PTm k} (s : Γ ⊢[PRAAx] S' ≐ S + monus g₀ g₁)
    (hm : Γ ⊢[PRAAx] le g₁ g₀) (ih : Γ ⊢[PRAAx] S + g₀ ≐ G) : Γ ⊢[PRAAx] S' + g₁ ≐ G := by
  ipra_lc natEq s + natEq (AbelParts.max_eq (Γ := Γ) g₁ g₀) + natEq hm + natEq ih

/-- The step of a scaled comparison of sums: `S' = S + f`, `T' = T + t`, `S ≤ K T`, `f ≤ K t` give `S' ≤ K T'`. -/
theorem abel_scale_step {S S' T T' f t K : PTm k} (e₁ : Γ ⊢[PRAAx] S' ≐ S + f) (e₂ : Γ ⊢[PRAAx] T' ≐ T + t)
    (ih : Γ ⊢[PRAAx] le S (K * T)) (pt : Γ ⊢[PRAAx] le f (K * t)) : Γ ⊢[PRAAx] le S' (K * T') := by
  have e₁' := natEq e₁; have e₂' := natEq e₂
  ipra_le sl ih + sl pt with 𝔞 K * e₂' - e₁'

/-- If `f(i, x) ≤ K h(i, y)` for `i < N`, then `Σ_{i<N} f(i, x) ≤ K Σ_{i<N} h(i, y)`. -/
theorem abel_sum_le_scale (f h : PTm 2) (x y K N : PTm k)
    (hf : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      le (inst2 f (var 0) (Syn.shift x)) (Syn.shift K * inst2 h (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] le (ap2 (sumF f) N x) (K * ap2 (sumF h) N y) := by
  let P : Fm PTm (k + 1) :=
    le (ap2 (sumF f) (var 0) (Syn.shift x)) (Syn.shift K * ap2 (sumF h) (var 0) (Syn.shift y))
  have atBound : Γ ⊢[PRAAx] P.subst (Syn.inst N) := by
    refine qfIndUpTo N (le_QF _ _) ?_ ?_
    · have base : Γ ⊢[PRAAx] le (ap2 (sumF f) zero x) (K * ap2 (sumF h) zero y) :=
        le_congr (sum_zero f x).eqSymm ((congrMul (.eqRefl K) (sum_zero h y)).eqTrans (mul_zero K)).eqSymm
          (le_refl zero)
      first
      | (simp only [P, subst_le, subst_ap2, PTm.subst_mul, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
         exact base)
      | (simpa [P] using base)
    · simp only [P, subst_le, subst_ap2, PTm.subst_mul, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
      refine .impI ?_
      exact abel_scale_step (sum_succ' f (var 0) (Syn.shift x)) (sum_succ' h (var 0) (Syn.shift y)) Prf.hyp1
        (.impE hf.allOpen.wk.wk Prf.hyp0)
  simpa [P] using atBound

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
    exact (congrMul (.eqRefl _) hm).eqTrans (mul_zero _)
  have p := AbelParts.abel_parts (Γ := Γ) a g N y
  ipra_lc natEq p - natEq hz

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
  let P : Fm PTm (k + 1) :=
    ap2 (sumF (abTB g)) (var 0) (Syn.shift y) + inst2 g (var 0) (Syn.shift y) ≐ inst2 g zero (Syn.shift y)
  have atBound : Γ ⊢[PRAAx] P.subst (Syn.inst M) := by
    refine qfIndUpTo M trivial ?_ ?_
    · have base : Γ ⊢[PRAAx] ap2 (sumF (abTB g)) zero y + inst2 g zero y ≐ inst2 g zero y :=
        (congrAdd (sum_zero (abTB g) y) (.eqRefl _)).eqTrans (zero_add _)
      first
      | (simp only [P, Fm.subst_eq, PTm.subst_add, subst_ap2, subst_inst2, Syn.subst_var, Syn.inst_zero,
          Syn.subst_inst_shift, ConciseIPRA.PTm.subst_zero]
         exact base)
      | (simpa [P] using base)
    · simp only [P, Fm.subst_eq, PTm.subst_add, subst_ap2, subst_inst2, Syn.subst_var, Syn.repl_zero,
        subst_repl_shift, ConciseIPRA.PTm.subst_zero]
      refine .impI ?_
      let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift M) :: P :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx] ap2 (sumF (abTB g)) (var 0) (Syn.shift y) + inst2 g (var 0) (Syn.shift y) ≐
          inst2 g zero (Syn.shift y) := Prf.hyp1
      have hm : Δ ⊢[PRAAx] le (inst2 g (succ (var 0)) (Syn.shift y)) (inst2 g (var 0) (Syn.shift y)) :=
        .impE hg.allOpen.wk.wk Prf.hyp0
      have s : Δ ⊢[PRAAx] ap2 (sumF (abTB g)) (succ (var 0)) (Syn.shift y) ≐
          ap2 (sumF (abTB g)) (var 0) (Syn.shift y) +
            monus (inst2 g (var 0) (Syn.shift y)) (inst2 g (succ (var 0)) (Syn.shift y)) := by
        have s0 := sum_succ' (Γ := Δ) (abTB g) (var 0) (Syn.shift y)
        rw [inst2_abTB] at s0
        exact s0
      exact abel_tele_step s hm ih
  simpa [P] using atBound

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
    ipra_lc 𝔞 K * natEq tel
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
  ipra_lc natEq ep - natEq em

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
