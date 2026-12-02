import IPRADerivations.AnalyticNumberTheory.SymmetryBound

/-!
# Hyperbola sums of monotone functions (`pnt_ipra_constructive_2026-11-14`, towards `sb:weighted-sum`)

Packet: `analytic-number-theory/pnt_ipra_constructive_2026-11-14`, `selberg.tex`, proof of Lemma `sb:weighted-sum`:
the exact identity for `R(x)(log x)²` rearranges sums `Σ_{n≤x} a(n) H(x/n)` of a monotone step function
`H` (`ψ`, `ψ · log`, `⌊·⌋`) and sums over `ab ≤ x`. In finite form every such sum is a summatory function of a
Dirichlet convolution: for a body `H` with `H(0) = 0` and `H(k) ≤ H(k+1)`,

  `Σ_{1≤d≤x} a(d) H(⌊x/d⌋) = Σ_{n≤x} (a * ΔH)(n)`,  `ΔH(j) = H(j) − H(j − 1)`.

* `dH`, `inst2_dH`, `tele`: `Σ_{k≤m} ΔH(k) = H(m) − H(0)`, by bounded additivity and `sum_shift`;
* `hRB`, `compose`: the displayed identity, from `ConvSummatory.conv_summatory` with `b = ΔH`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.SummatoryCompose

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.ConvSummatory (bS inst2_bS Bs RB RB_at conv_summatory)
open LeanProofs.IPRA.Signum (sg)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

section Compose

variable (h : PTm 2)

/-- `ΔH(j) = H(j) − H(j − 1)` (truncated; `ΔH(0) = 0`). -/
def dH : PTm 2 := monus h (Syn.subst ![pred (var 0), var 1] h)

theorem inst2_dH (k y : PTm n) : inst2 (dH h) k y = monus (inst2 h k y) (inst2 h (pred k) y) := by
  have e : Syn.subst ![k, y] (Syn.subst ![pred (var 0), var 1] h) = inst2 h (pred k) y := by
    simp only [inst2, Syn.subst_subst]; congr 1; funext i; fin_cases i <;> simp
  simp only [inst2, dH, PTm.subst_monus] at e ⊢
  rw [e]

/-- Monotonicity of `H` at every argument and parameter, as a schematic hypothesis. -/
def Mono : Prop := ∀ {m : ℕ} {Δ : List (Fm PTm m)} (k y : PTm m), Δ ⊢[PRAAx] le (inst2 h k y) (inst2 h (succ k) y)

/-- `Σ_{k<m} ΔH(k + 1) = H(m) − H(0)`. -/
theorem tele (hm : Mono h) (m y : PTm n) : Γ ⊢[PRAAx] Bs (dH h) m y + inst2 h zero y ≐ inst2 h m y := by
  have split : Γ ⊢[PRAAx] ap2 (sumF (bS h)) m y ≐ ap2 (sumF h) m y + Bs (dH h) m y := by
    refine (sum_congr_bounded (bS h) (addBody h (bS (dH h))) y y m (.allI (.impI ?_))).eqTrans
      (sum_add _ _ _ _)
    rw [inst2_addBody, inst2_bS, inst2_bS, inst2_dH]
    exact (eq_add_of_le (hm _ _)).eqTrans
      (congrAdd (.eqRefl _) (congrMonus (.eqRefl _) (congrInst2 h (pred_succ _).eqSymm (.eqRefl _))))
  refine add_left_cancel (a := ap2 (sumF h) m y) ((add_assoc _ _ _).eqSymm.eqTrans ?_)
  refine (congrAdd split (.eqRefl _)).eqSymm.eqTrans ((add_comm _ _).eqTrans ?_)
  exact (sum_shift h m y).eqSymm.eqTrans (sum_succ' h m y)

variable (a : PTm 2)

/-- `[d ≥ 1] a(d, y) H(⌊x/d⌋, y)` over `0 = d`, `1 = (x, y)`. -/
def hRB : PTm 2 := (sg (var 0) * Syn.subst ![var 0, sndT (var 1)] a) *
  Syn.subst ![quo (fstT (var 1)) (var 0), sndT (var 1)] h

theorem inst2_hRB (d z : PTm n) :
    inst2 (hRB h a) d z = (sg d * inst2 a d (sndT z)) * inst2 h (quo (fstT z) d) (sndT z) := by
  have ha : Syn.subst ![d, z] (Syn.subst ![var 0, sndT (var 1)] a) = inst2 a d (sndT z) := by
    simp only [inst2, Syn.subst_subst]; congr 1; funext i; fin_cases i <;> simp
  have hh : Syn.subst ![d, z] (Syn.subst ![quo (fstT (var 1)) (var 0), sndT (var 1)] h) =
      inst2 h (quo (fstT z) d) (sndT z) := by
    simp only [inst2, Syn.subst_subst]; congr 1; funext i; fin_cases i <;> simp
  simp only [inst2, hRB, PTm.subst_mul, ha, hh]
  simp [sg]

theorem hRB_at (h a : PTm 2) (d X y : PTm n) :
    Γ ⊢[PRAAx] inst2 (hRB h a) d (pairT X y) ≐ (sg d * inst2 a d y) * inst2 h (quo X d) y := by
  rw [inst2_hRB]
  exact congrMul (congrMul (.eqRefl _) (congrInst2 a (.eqRefl _) (snd_pair _ _)))
    (congrInst2 h (congrAp2 quoF (fst_pair _ _) (.eqRefl _)) (snd_pair _ _))

/-- `Σ_{1≤d≤x} a(d) H(⌊x/d⌋) = Σ_{n≤x} (a * ΔH)(n)` for monotone `H` with `H(0) = 0`. -/
theorem compose (hm : Mono h) (h0 : ∀ {m : ℕ} {Δ : List (Fm PTm m)} (y : PTm m), Δ ⊢[PRAAx] inst2 h zero y ≐ zero)
    (x y : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (hRB h a)) (succ x) (pairT x y) ≐ ap2 (sumF (cvF a (dH h))) (succ x) y := by
  refine .eqTrans ?_ (conv_summatory a (dH h) x y).eqSymm
  refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  rw [shift_pairT]
  refine (hRB_at h a _ _ _).eqTrans (.eqTrans ?_ (RB_at a (dH h) _ _ _).eqSymm)
  refine congrMul (.eqRefl _) ?_
  exact (tele h hm _ _).eqSymm.eqTrans
    ((congrAdd (.eqRefl _) (h0 _)).eqTrans (add_zero _))

end Compose

end LeanProofs.IPRA.AnalyticNumberTheory.SummatoryCompose

export_ipra AnalyticNumberTheory.SummatoryCompose (Mono inst2_hRB)
