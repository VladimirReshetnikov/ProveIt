import IPRADerivations.AnalyticNumberTheory.GRH.ScanState

/-!
# GRH in iPRA, step 41: every accepted label survives until the scan reaches it

Fix a label `L = (t₀ + 1, a₀)` that is accepted for the input `F = (d, w)`: `irred(L) ≥ 1` and
`divides(L, F) = 1`. Along the residual scan of `GRH/ScanState`, `L` keeps dividing the residual
until its own position (`surv_outer`). Every earlier label `G` either leaves the residual alone
(`χ = 0`) or is divided out of it (`χ = 1`); in the second case `G ≠ L` as labels (they sit at
different positions) and `GRH/ScanTransfer.divides_transfer` passes `L` through the quotient
(`surv_step`).

The label is a fixed parameter, so each induction formula is the single conjunction `survInv`:
the accounting of `GRH/ScanState.accInv` and the equation `divides(L, residual) = 1`. There are two
quantifier-free inductions, one inside the other: over `a` within one degree (`surv_inner`), and
over the degrees `t ≤ t₀` (`surv_outer`).
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## The two cases of a step -/

theorem step_zero {p e a S : PTm k} (h0 : Γ ⊢[PRAAx] chg p e a S ≐ zero) :
    Γ ⊢[PRAAx] (rOf (stepS p e a S) ≐ rOf S) ⋏ (dOf (stepS p e a S) ≐ dOf S) := by
  have hχe : Γ ⊢[PRAAx] chg p e a S * e ≐ zero := (congrMul h0 (.eqRefl _)).eqTrans (zero_mul _)
  refine .andI ((r_mk _ _ _).eqTrans ((congrMonus (.eqRefl _) hχe).eqTrans (monus_zero _))) ?_
  exact (d_mk _ _ _).eqTrans ((congrAdd ((congrMul h0 (.eqRefl _)).eqTrans (zero_mul _))
    ((congrMul ((congrMonus (.eqRefl _) h0).eqTrans (monus_zero _)) (.eqRefl _)).eqTrans (one_mul _))).eqTrans
    (zero_add _))

theorem step_one {p e a S : PTm k} (h1 : Γ ⊢[PRAAx] chg p e a S ≐ succ zero) :
    Γ ⊢[PRAAx] (rOf (stepS p e a S) ≐ monus (rOf S) e) ⋏ (dOf (stepS p e a S) ≐ qS p e a S) := by
  have hχe : Γ ⊢[PRAAx] chg p e a S * e ≐ e := (congrMul h1 (.eqRefl _)).eqTrans (one_mul _)
  refine .andI ((r_mk _ _ _).eqTrans (congrMonus (.eqRefl _) hχe)) ?_
  exact (d_mk _ _ _).eqTrans ((congrAdd ((congrMul h1 (.eqRefl _)).eqTrans (one_mul _))
    ((congrMul ((congrMonus (.eqRefl _) h1).eqTrans (monus_self _)) (.eqRefl _)).eqTrans (zero_mul _))).eqTrans
    (add_zero _))

/-- The divisor bit of a fixed label is a function of the residual. -/
theorem divR_congr {p e a r r' D D' : PTm k} (hr : Γ ⊢[PRAAx] r ≐ r') (hD : Γ ⊢[PRAAx] D ≐ D') :
    Γ ⊢[PRAAx] app PacketPolynomial.divides (five p e a r D) ≐ app PacketPolynomial.divides (five p e a r' D') := by
  refine congrApp _ (fun i => ?_)
  rcases casesFive i with h | h | h | h | h <;> subst i
  · exact .eqRefl _
  · exact .eqRefl _
  · exact .eqRefl _
  · exact hr
  · exact hD

/-! ## The survival invariant -/

/-- Accounting, and the label `(e₀, a₀)` divides the residual. -/
abbrev survInv (p d₀ e₀ a₀ S : PTm k) : Fm PTm k :=
  accInv p d₀ S ⋏ (app PacketPolynomial.divides (five p e₀ a₀ (rOf S) (dOf S)) ≐ succ zero)

theorem subst_survInv {m : Nat} (σ : Fin k → PTm m) (p d₀ e₀ a₀ S : PTm k) :
    (survInv p d₀ e₀ a₀ S).subst σ =
      survInv (Syn.subst σ p) (Syn.subst σ d₀) (Syn.subst σ e₀) (Syn.subst σ a₀) (Syn.subst σ S) := by
  simp only [survInv, accInv, rOf, dOf, cOf, Fm.subst_and, Fm.subst_eq, subst_lt, PTm.subst_add, subst_app5,
    subst_fstT, subst_sndT, pw, subst_ap2, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

theorem survInv_congr {p d₀ e₀ a₀ S S' : PTm k} (h : Γ ⊢[PRAAx] S ≐ S')
    (hi : Γ ⊢[PRAAx] survInv p d₀ e₀ a₀ S) : Γ ⊢[PRAAx] survInv p d₀ e₀ a₀ S' := by
  have hr : Γ ⊢[PRAAx] rOf S ≐ rOf S' := congrFstT (congrFstT h)
  have hd : Γ ⊢[PRAAx] dOf S ≐ dOf S' := congrSndT (congrFstT h)
  have hc : Γ ⊢[PRAAx] cOf S ≐ cOf S' := congrSndT h
  have hacc := Prf.andE₁ hi
  refine .andI (.andI ((congrAdd hr hc).eqSymm.eqTrans (Prf.andE₁ hacc)) ?_) ?_
  · exact lt_congr hd (congrAp2 powF hr (.eqRefl p)) (Prf.andE₂ hacc)
  · exact (divR_congr hr hd).eqSymm.eqTrans (Prf.andE₂ hi)

/-! ## One step -/

/-- A step at a label `(e, a)` different from `(e₀, a₀)` keeps the survival invariant. -/
theorem surv_step {p e a e₀ a₀ d₀ S : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p))
    (ha : Γ ⊢[PRAAx] lt a (pw p e)) (ha₀ : Γ ⊢[PRAAx] lt a₀ (pw p e₀)) (he₀ : Γ ⊢[PRAAx] le (succ zero) e₀)
    (hirr₀ : Γ ⊢[PRAAx] le (succ zero) (app PacketPolynomial.irred (three p e₀ a₀)))
    (hdist : Γ ⊢[PRAAx] neg ((e₀ ≐ e) ⋏ (a₀ ≐ a)))
    (hinv : Γ ⊢[PRAAx] survInv p d₀ e₀ a₀ S) : Γ ⊢[PRAAx] survInv p d₀ e₀ a₀ (stepS p e a S) := by
  have hacc : Γ ⊢[PRAAx] accInv p d₀ S := Prf.andE₁ hinv
  have hL : Γ ⊢[PRAAx] app PacketPolynomial.divides (five p e₀ a₀ (rOf S) (dOf S)) ≐ succ zero := Prf.andE₂ hinv
  have hD : Γ ⊢[PRAAx] lt (dOf S) (pw p (rOf S)) := Prf.andE₂ hacc
  refine .andI (Prf.andE₁ (acc_step hp2 ha hacc)) ?_
  refine .orE (bit_cases (chg_le_one p e a S)) ?_ ?_
  · -- `χ = 0`: the residual is unchanged.
    have hs := step_zero (Prf.hyp0 : ((chg p e a S ≐ zero) :: Γ) ⊢[PRAAx] chg p e a S ≐ zero)
    exact (divR_congr (Prf.andE₁ hs) (Prf.andE₂ hs)).eqTrans hL.wk
  · -- `χ = 1`: `G = (e, a)` is accepted and divides the residual; pass `L` through the quotient.
    let Δ : List (Fm PTm k) := (chg p e a S ≐ succ zero) :: Γ
    have h1 : Δ ⊢[PRAAx] chg p e a S ≐ succ zero := Prf.hyp0
    have h1' : Δ ⊢[PRAAx] le (succ zero) (chg p e a S) := le_congr (.eqRefl _) h1.eqSymm (le_refl _)
    have hdivG : Δ ⊢[PRAAx] app PacketPolynomial.divides (five p e a (rOf S) (dOf S)) ≐ succ zero :=
      right_eq_one (divides_le_one _ _ _ _ _) h1'
    have hirrG : Δ ⊢[PRAAx] le (succ zero) (app PacketPolynomial.irred (three p e a)) := one_le_left h1'
    have hs := step_one h1
    have ht := divides_transfer hp2.wk hpc.wk ha₀.wk ha.wk hD.wk he₀.wk hirr₀.wk hirrG hdist.wk hdivG hL.wk
      (le_refl (succ (rOf S) + succ (rOf S) + succ (rOf S)))
    exact (divR_congr (Prf.andE₁ hs) (Prf.andE₂ hs)).eqTrans ht

/-! ## Shifted hypotheses -/

theorem shift_prime {p : PTm k} (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p)) :
    Γ.map Fm.shift ⊢[PRAAx] le (succ zero) (ap1 primeCode (Syn.shift p)) := by
  have h := Order.shift_le hpc
  rw [shf_ap1, shift_succ'', shf_zero] at h
  exact h

theorem shift_irred {p e a : PTm k} (h : Γ ⊢[PRAAx] le (succ zero) (app PacketPolynomial.irred (three p e a))) :
    Γ.map Fm.shift ⊢[PRAAx] le (succ zero)
      (app PacketPolynomial.irred (three (Syn.shift p) (Syn.shift e) (Syn.shift a))) := by
  have h' := Order.shift_le h
  rw [shf_three, shift_succ'', shf_zero] at h'
  exact h'

/-! ## The scan within one degree -/

/-- The labels `(e, a)`, `a < A ≤ p^e`, all differ from `(e₀, a₀)`: the invariant survives them. -/
theorem surv_inner {p e S₀ A e₀ a₀ d₀ : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p)) (hA : Γ ⊢[PRAAx] le A (pw p e))
    (ha₀ : Γ ⊢[PRAAx] lt a₀ (pw p e₀)) (he₀ : Γ ⊢[PRAAx] le (succ zero) e₀)
    (hirr₀ : Γ ⊢[PRAAx] le (succ zero) (app PacketPolynomial.irred (three p e₀ a₀)))
    (hd : (lt (var 0) (Syn.shift A) :: Γ.map Fm.shift) ⊢[PRAAx]
      neg ((Syn.shift e₀ ≐ Syn.shift e) ⋏ (Syn.shift a₀ ≐ var 0)))
    (h0 : Γ ⊢[PRAAx] survInv p d₀ e₀ a₀ S₀) : Γ ⊢[PRAAx] survInv p d₀ e₀ a₀ (inAt p e S₀ A) := by
  let sh : PTm k → PTm (k + 1) := Syn.shift
  let P : Fm PTm (k + 1) := survInv (sh p) (sh d₀) (sh e₀) (sh a₀) (inAt (sh p) (sh e) (sh S₀) (var 0))
  have hP : P.QF := ⟨⟨trivial, lt_QF _ _⟩, trivial⟩
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, sh, subst_survInv, subst_inAt, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    exact survInv_congr (in_zero p e S₀).eqSymm h0
  have step : P :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift A) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, sh, subst_survInv, subst_inAt, Syn.subst_var, Syn.repl_zero,
      subst_repl_shift]
    refine .impI ?_
    let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift A) :: P :: Γ.map Fm.shift
    have ih : Δ ⊢[PRAAx] survInv (sh p) (sh d₀) (sh e₀) (sh a₀) (inAt (sh p) (sh e) (sh S₀) (var 0)) := Prf.hyp1
    have hAs := Order.shift_le hA
    rw [shf_pw] at hAs
    have ha : Δ ⊢[PRAAx] lt (var 0) (pw (sh p) (sh e)) := lt_of_lt_of_le Prf.hyp0 hAs.wk.wk
    have hdΔ : Δ ⊢[PRAAx] neg ((sh e₀ ≐ sh e) ⋏ (sh a₀ ≐ var 0)) :=
      hd.weaken (List.cons_subset_cons _ (List.subset_cons_self _ _))
    have hs := surv_step (shift_two_le hp2).wk.wk (shift_prime hpc).wk.wk ha (shift_lt_pw ha₀).wk.wk
      (Order.shift_one_le he₀).wk.wk (shift_irred hirr₀).wk.wk hdΔ ih
    exact survInv_congr (in_succ _ _ _ _).eqSymm hs
  have h := qfIndAtMost (P := P) (le_refl A) hP base step
  simp only [P, sh, subst_survInv, subst_inAt, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h
  exact h

/-! ## The whole scan up to the label -/

/-- An accepted label `(t₀ + 1, a₀)` of `F = (d, w)` divides the residual at its own position. -/
theorem surv_outer {p d w t₀ a₀ : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p)) (hw : Γ ⊢[PRAAx] lt w (pw p d))
    (ha₀ : Γ ⊢[PRAAx] lt a₀ (pw p (succ t₀)))
    (hirr₀ : Γ ⊢[PRAAx] le (succ zero) (app PacketPolynomial.irred (three p (succ t₀) a₀)))
    (hdivF : Γ ⊢[PRAAx] app PacketPolynomial.divides (five p (succ t₀) a₀ d w) ≐ succ zero) :
    Γ ⊢[PRAAx] survInv p d (succ t₀) a₀ (inAt p (succ t₀) (outAt p d w t₀) a₀) := by
  have he₀ : Γ ⊢[PRAAx] le (succ zero) (succ t₀) := Order.succ_le_succ (zero_le t₀)
  let sh : PTm k → PTm (k + 1) := Syn.shift
  let Q : Fm PTm (k + 1) := survInv (sh p) (sh d) (succ (sh t₀)) (sh a₀) (outAt (sh p) (sh d) (sh w) (var 0))
  have hQ : Q.QF := ⟨⟨trivial, lt_QF _ _⟩, trivial⟩
  -- At `t = 0` the state is the input with charge `0`.
  have base : Γ ⊢[PRAAx] Q.subst (Syn.inst zero) := by
    simp only [Q, sh, subst_survInv, subst_outAt, ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift]
    refine survInv_congr (out_zero p d w).eqSymm ?_
    refine .andI (.andI ((congrAdd (r_mk _ _ _) (c_mk _ _ _)).eqTrans (add_zero _)) ?_) ?_
    · exact lt_congr (d_mk _ _ _).eqSymm (congrAp2 powF (r_mk _ _ _).eqSymm (.eqRefl p)) hw
    · exact (divR_congr (r_mk _ _ _) (d_mk _ _ _)).eqTrans hdivF
  -- A whole degree `t + 1 < t₀ + 1` passes: its labels have the wrong degree.
  have step : Q :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift t₀) ⟶ Q.subst (Syn.repl (succ (var 0))) := by
    simp only [Q, sh, subst_survInv, subst_outAt, ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.repl_zero,
      subst_repl_shift]
    refine .impI ?_
    let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift t₀) :: Q :: Γ.map Fm.shift
    have ih : Δ ⊢[PRAAx] survInv (sh p) (sh d) (succ (sh t₀)) (sh a₀) (outAt (sh p) (sh d) (sh w) (var 0)) :=
      Prf.hyp1
    have hlt : Δ ⊢[PRAAx] lt (var 0) (sh t₀) := Prf.hyp0
    have hlts := Order.shift_lt hlt
    have hd : (lt (var 0) (Syn.shift (pw (sh p) (succ (var 0)))) :: Δ.map Fm.shift) ⊢[PRAAx]
        neg ((Syn.shift (succ (sh t₀)) ≐ Syn.shift (succ (var 0))) ⋏ (Syn.shift (sh a₀) ≐ var 0)) := by
      simp only [shift_succ'']
      refine .impI ?_
      -- `t₀ + 1 = t + 1` gives `t₀ = t`, against `t < t₀`.
      exact not_succ_le_self _ _ (le_congr (.eqRefl _) (succ_inj (Prf.andE₁ Prf.hyp0)) hlts.wk.wk)
    have ha₀s := shift_lt_pw ha₀
    rw [shift_succ''] at ha₀s
    have he₀s := Order.shift_one_le he₀
    rw [shift_succ''] at he₀s
    have hirrs := shift_irred hirr₀
    rw [shift_succ''] at hirrs
    have hs := surv_inner (shift_two_le hp2).wk.wk (shift_prime hpc).wk.wk (le_refl _)
      ha₀s.wk.wk he₀s.wk.wk hirrs.wk.wk hd ih
    exact survInv_congr (out_succ _ _ _ _).eqSymm hs
  have hT := qfIndAtMost (P := Q) (le_refl t₀) hQ base step
  simp only [Q, sh, subst_survInv, subst_outAt, ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift] at hT
  -- Within the degree `t₀ + 1`, the labels `a < a₀` differ from `a₀`.
  have hd₀ : (lt (var 0) (Syn.shift a₀) :: Γ.map Fm.shift) ⊢[PRAAx]
      neg ((Syn.shift (succ t₀) ≐ Syn.shift (succ t₀)) ⋏ (Syn.shift a₀ ≐ var 0)) := by
    refine .impI ?_
    have hc : (((Syn.shift (succ t₀) ≐ Syn.shift (succ t₀)) ⋏ (Syn.shift a₀ ≐ var 0)) ::
        lt (var 0) (Syn.shift a₀) :: Γ.map Fm.shift) ⊢[PRAAx] Syn.shift a₀ ≐ var 0 := Prf.andE₂ Prf.hyp0
    exact not_succ_le_self _ _ (le_congr (.eqRefl _) hc Prf.hyp1)
  exact surv_inner hp2 hpc (le_of_lt ha₀) ha₀ he₀ hirr₀ hd₀ hT

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
