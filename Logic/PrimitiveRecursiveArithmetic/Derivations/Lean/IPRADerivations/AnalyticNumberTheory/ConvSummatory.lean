import IPRADerivations.AnalyticNumberTheory.ConvolutionAssoc

/-!
# The summatory function of a Dirichlet convolution (`pnt_ipra_constructive_2026-11-14`, towards `sb:symmetry`)

Packet: `analytic-number-theory/pnt_ipra_constructive_2026-11-14`, `selberg.tex`, proof of Lemma `sb:symmetry`:
"For each `d ≤ x`, apply (sb:comparison-error) at `y = x/d`. Since `|μ(d)| ≤ 1`, reversing finite sums gives …".
The reversal is the hyperbola-free swap of a convolution's summatory function, proved here for any two bodies
`a, b` with a common parameter `y`:

  `Σ_{n≤x} (a * b)(n, y) = Σ_{1≤d≤x} a(d, y) B(⌊x/d⌋, y)`,   `B(m, y) = Σ_{1≤k≤m} b(k, y)`   (`conv_summatory`).

The proof is one QF induction on `x`: the step `⌊(x+1)/d⌋ = ⌊x/d⌋ + [d ∣ x+1]` (`SummatoryPhi.quo_succ_readback`) adds
exactly the terms `a(d) b((x+1)/d)` of `(a * b)(x+1)` (`row_step`).
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.ConvSummatory

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.DirichletLeibniz (cvB conv cv_at)
open LeanProofs.IPRA.AnalyticNumberTheory.SummatoryPhi (quo_lt_self quo_succ_readback)
open LeanProofs.IPRA.Signum (sg sg_zero)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

section Summatory

variable (a b : PTm 2)

/-- `b(k + 1, y)`. -/
def bS : PTm 2 := Syn.subst ![succ (var 0), var 1] b

theorem inst2_bS (k y : PTm n) : inst2 (bS b) k y = inst2 b (succ k) y :=
  inst2_shiftBody b k y

/-- `B(m, y) = Σ_{k<m} b(k + 1, y)`. -/
abbrev Bs (m y : PTm n) : PTm n := ap2 (sumF (bS b)) m y

/-- `[d ≥ 1] a(d, y) B(⌊x/d⌋, y)` with `z = (x, y)`. -/
def RB : PTm 2 := (sg (var 0) * Syn.subst ![var 0, sndT (var 1)] a) *
  ap2 (sumF (bS b)) (quo (fstT (var 1)) (var 0)) (sndT (var 1))

theorem inst2_RB (d z : PTm n) :
    inst2 (RB a b) d z = (sg d * inst2 a d (sndT z)) * Bs b (quo (fstT z) d) (sndT z) := by
  simp only [inst2, RB, PTm.subst_mul, subst_reindex2]
  simp

theorem RB_at (d X y : PTm n) :
    Γ ⊢[PRAAx] inst2 (RB a b) d (pairT X y) ≐ (sg d * inst2 a d y) * Bs b (quo X d) y := by
  rw [inst2_RB]
  exact congrMul (congrMul (.eqRefl _) (congrInst2 a (.eqRefl _) (snd_pair _ _)))
    (congrAp2 _ (congrAp2 quoF (fst_pair _ _) (.eqRefl _)) (snd_pair _ _))

/-- The pointwise step: `a(d) B(⌊(x+1)/d⌋) = a(d) B(⌊x/d⌋) + [d ∣ x+1] a(d) b((x+1)/d)`. -/
theorem row_step (d x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (RB a b) d (pairT (succ x) y) ≐
      inst2 (RB a b) d (pairT x y) + inst2 (cvB a b) d (pairT (succ x) y) := by
  refine (RB_at a b _ _ _).eqTrans (.eqTrans ?_ (congrAdd (RB_at a b _ _ _) (cv_at _ _ _ _ _)).eqSymm)
  have step := quo_succ_readback (Γ := Γ) x d
  refine .orE (Common.eqb_zero_or_one (rem (succ x) d) zero) ?_ ?_
  · have e : ((eqb (rem (succ x) d) zero ≐ zero) :: Γ) ⊢[PRAAx] eqb (rem (succ x) d) zero ≐ zero := Prf.hyp0
    have q := step.wk.eqTrans ((congrAdd (.eqRefl _) e).eqTrans (add_zero _))
    have same := congrAp2 (sumF (bS b)) q (.eqRefl y)
    ipra_lc 𝔞 (sg d) * 𝔞 (inst2 a d y) * (natEq same - 𝔞 (inst2 b (quo (succ x) d) y) * natEq e)
  · have e : ((eqb (rem (succ x) d) zero ≐ one) :: Γ) ⊢[PRAAx] eqb (rem (succ x) d) zero ≐ one := Prf.hyp0
    have q := step.wk.eqTrans ((congrAdd (.eqRefl _) e).eqTrans (succ_eq_add_one _).eqSymm)
    have sum := sum_succ' (Γ := (eqb (rem (succ x) d) zero ≐ one) :: Γ) (bS b) (quo x d) y
    rw [inst2_bS] at sum
    have next := (congrAp2 (sumF (bS b)) q (.eqRefl y)).eqTrans sum
    have term := congrInst2 b q (.eqRefl y)
    ipra_lc 𝔞 (sg d) * 𝔞 (inst2 a d y) * (natEq next - natEq term - 𝔞 (inst2 b (quo (succ x) d) y) * natEq e)

/-- Variables `0 = x`, `1 = y`. -/
private abbrev csF : Fm PTm 2 :=
  ap2 (sumF (cvF a b)) (succ (var 0)) (var 1) ≐ ap2 (sumF (RB a b)) (succ (var 0)) (pairT (var 0) (var 1))

theorem shift_succ_x (x : PTm n) : Syn.shift (succ x) = succ (Syn.shift x) := by simp [Syn.shift]

/-- The step `x → x + 1` of `conv_summatory`. -/
theorem cs_step (x y : PTm n)
    (ih : Γ ⊢[PRAAx] ap2 (sumF (cvF a b)) (succ x) y ≐ ap2 (sumF (RB a b)) (succ x) (pairT x y)) :
    Γ ⊢[PRAAx] ap2 (sumF (cvF a b)) (succ (succ x)) y ≐
      ap2 (sumF (RB a b)) (succ (succ x)) (pairT (succ x) y) := by
  have l := sum_succ' (Γ := Γ) (cvF a b) (succ x) y
  rw [inst2_cvF] at l
  have s := sum_add2 (Γ := Γ) (RB a b) (cvB a b) (RB a b) (K := succ (succ x)) (x := pairT x y)
    (x' := pairT (succ x) y) (z := pairT (succ x) y) (.allI (.impI (by
      simp only [shift_pairT]
      rw [shift_succ_x]
      exact row_step a b _ _ _)))
  have r := sum_succ' (Γ := Γ) (RB a b) (succ x) (pairT x y)
  have z : Γ ⊢[PRAAx] inst2 (RB a b) (succ x) (pairT x y) ≐ zero :=
    (RB_at a b _ _ _).eqTrans (mul_eq_zero_of_right ((congrAp2 _ (quo_lt_self x) (.eqRefl _)).eqTrans
      (sum_zero _ _)))
  ipra_lc natEq l + natEq ih - natEq s - natEq r - natEq z

private theorem cs₀ : ([] : List (Fm PTm 2)) ⊢[PRAAx] csF a b := by
  ipra_ind [subst_ap2, subst_pairT]
  · have l := sum_singleton (Γ := ([] : List (Fm PTm 1))) (cvF a b) (var 0)
    rw [inst2_cvF] at l
    have c := sum_singleton (Γ := ([] : List (Fm PTm 1))) (cvB a b) (pairT zero (var 0))
    have r := sum_singleton (Γ := ([] : List (Fm PTm 1))) (RB a b) (pairT zero (var 0))
    have cz := (cv_at (Γ := ([] : List (Fm PTm 1))) a b zero zero (var 0)).eqTrans
      (zero_mul_l (zero_mul_l sg_zero _) _)
    have rz := (RB_at (Γ := ([] : List (Fm PTm 1))) a b zero zero (var 0)).eqTrans
      (zero_mul_l (zero_mul_l sg_zero _) _)
    exact (l.eqTrans (c.eqTrans cz)).eqTrans (r.eqTrans rz).eqSymm
  · exact cs_step a b _ _ Prf.hyp0

/-- The summatory function of a convolution:
`Σ_{n≤x} (a * b)(n, y) = Σ_{1≤d≤x} a(d, y) B(⌊x/d⌋, y)` with `B(m, y) = Σ_{1≤k≤m} b(k, y)`. -/
theorem conv_summatory (x y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (cvF a b)) (succ x) y ≐ ap2 (sumF (RB a b)) (succ x) (pairT x y) := by
  have i := inst (Γ := Γ) (cs₀ a b) (![x, y] : Fin 2 → PTm n)
  simpa using i

end Summatory

end LeanProofs.IPRA.AnalyticNumberTheory.ConvSummatory

export_ipra AnalyticNumberTheory.ConvSummatory (RB_at conv_summatory inst2_bS)
