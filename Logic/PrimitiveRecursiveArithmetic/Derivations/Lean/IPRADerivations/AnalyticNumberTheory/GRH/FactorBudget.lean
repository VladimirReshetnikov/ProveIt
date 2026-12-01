import IPRADerivations.AnalyticNumberTheory.GRH.ScanSurvival
import IPRADerivations.AnalyticNumberTheory.GRH.ResidueWord

/-!
# GRH in iPRA, step 42: the factor budget, and GRH from the two ratio bounds

At a prime `p` (the packet's test) and for every monic input `F = (d, w)`,

    factorSum(p, j, d, w) ≤ d                                          (`factor_budget`).

The packet's sum runs over the degrees `t < d` and, inside, over the lower words `a < p^{t+1}`, with
the term `mask(j, t) · (t + 1) · irred(t + 1, a) · divides(t + 1, a, d, w)` (`readFs`, `readFsInner`).
Along the residual scan of `GRH/ScanState` the partial sums stay at most the charged degree `c`:
a term `irred · divides(F) = 1` belongs to an accepted label, which divides the residual at its
position (`GRH/ScanSurvival.surv_outer`), so the scan charges it (`budget_inner`, `budget_outer`).
The mask is at most `1`. At the end `c ≤ r + c = d`.

With `F = X^m − 1`, whose lower word is `p ∸ 1` (`GRH/ResidueWord.residue_eq`), this is the
premise `factorWordBound` (`factor_word_bound`), derived in the empty context. So the closed
judgment `Prf PRAAx [] RiemannIPRA.GRH` follows from the two ratio bounds of the large range
alone (`grh_of_ratio_bounds_wide`), and from their classical-PRA derivations
(`grh_of_classical_ratio_bounds_wide`).
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open PacketLanguage
open LeanProofs.IPRA.Foundations.NegativeTranslation (CPRAAx qf_conservative)
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Reading the packet's sums -/

/-- The inner body of `factorSum`. -/
abbrev fsInner : E ["a", "t", "p", "k", "d", "w"] :=
  call PacketPolynomial.irred [v "p", v "t" + 1, v "a"] *
  call PacketPolynomial.divides [v "p", v "t" + 1, v "a", v "d", v "w"]

abbrev innerVal (V : Fin 5 → PTm k) (a : PTm k) : PTm k :=
  app PacketPolynomial.irred (three (V 1) (V 0 + num 1) a) *
    app PacketPolynomial.divides (five (V 1) (V 0 + num 1) a (V 3) (V 4))

theorem readFsInner (a : PTm k) (V : Fin 5 → PTm k) : Γ ⊢[PRAAx] bodyAt fsInner a V ≐ innerVal V a :=
  readMul (readCall3 _ (readVar _ _) (readAdd (readVar _ _) (readNum _ _)) (readVar _ _))
    (readCall5 _ (readVar _ _) (readAdd (readVar _ _) (readNum _ _)) (readVar _ _) (readVar _ _) (readVar _ _))

/-- The mask `[t + 1 ∣ j]` as read. -/
abbrev maskVal (W : Fin 4 → PTm k) (t : PTm k) : PTm k :=
  leBit (monus (W 1) (ap2 quotientR (W 1) (t + num 1) * (t + num 1))) (num 0) *
    leBit (num 0) (monus (W 1) (ap2 quotientR (W 1) (t + num 1) * (t + num 1)))

abbrev fsVal (W : Fin 4 → PTm k) (t : PTm k) : PTm k :=
  maskVal W t * (t + num 1) * aggAt .total fsInner (pw (W 0) (t + num 1)) (Fin.cases t W)

theorem readFs (t : PTm k) (W : Fin 4 → PTm k) : Γ ⊢[PRAAx] bodyAt fsBody t W ≐ fsVal W t :=
  readMul (readMul (readEqB (readModE (readVar _ _) (readAdd (readVar _ _) (readNum _ _))) (readNum _ _))
      (readAdd (readVar _ _) (readNum _ _)))
    (readAgg .total "a" fsInner (readPow (readVar _ _) (readAdd (readVar _ _) (readNum _ _))))

theorem casesThree' (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

theorem irred_congr {p e e' a : PTm k} (h : Γ ⊢[PRAAx] e ≐ e') :
    Γ ⊢[PRAAx] app PacketPolynomial.irred (three p e a) ≐ app PacketPolynomial.irred (three p e' a) := by
  refine congrApp _ (fun i => ?_)
  rcases casesThree' i with h' | h' | h' <;> subst i
  · exact .eqRefl _
  · exact h
  · exact .eqRefl _

theorem divides_congr_e {p e e' a d w : PTm k} (h : Γ ⊢[PRAAx] e ≐ e') :
    Γ ⊢[PRAAx] app PacketPolynomial.divides (five p e a d w) ≐ app PacketPolynomial.divides (five p e' a d w) := by
  refine congrApp _ (fun i => ?_)
  rcases casesFive i with h' | h' | h' | h' | h' <;> subst i
  · exact .eqRefl _
  · exact h
  · exact .eqRefl _
  · exact .eqRefl _
  · exact .eqRefl _

/-- A term of the packet's sum is at most `(t + 1)` times the inner sum, read at `succ t`. -/
theorem fs_term_le (t : PTm k) (W : Fin 4 → PTm k) :
    Γ ⊢[PRAAx] le (fsVal W t) (succ t * aggAt .total fsInner (pw (W 0) (succ t)) (Fin.cases t W)) := by
  have hs1 : Γ ⊢[PRAAx] succ t ≐ t + num 1 := succ_eq_add_one' (.eqRefl t)
  have hagg : Γ ⊢[PRAAx] aggAt .total fsInner (pw (W 0) (t + num 1)) (Fin.cases t W) ≐
      aggAt .total fsInner (pw (W 0) (succ t)) (Fin.cases t W) := by
    refine congrApp _ (fun i => ?_)
    refine Fin.cases ?_ (fun i => ?_) i
    · exact congrAp2 powF hs1.eqSymm (.eqRefl _)
    · exact .eqRefl _
  have hM : Γ ⊢[PRAAx] le (maskVal W t) (succ zero) :=
    le_congr (.eqRefl _) (one_mul _) (Common.mul_le_mul (leBit_le_one _ _) (leBit_le_one _ _))
  exact le_congr (.eqRefl _) (congrMul ((one_mul _).eqTrans hs1.eqSymm) hagg)
    (Common.mul_le_mul (Common.mul_le_mul hM (le_refl _)) (le_refl _))

/-! ## Congruence of the accounting -/

theorem acc_congr {p d₀ S S' : PTm k} (h : Γ ⊢[PRAAx] S ≐ S') (hi : Γ ⊢[PRAAx] accInv p d₀ S) :
    Γ ⊢[PRAAx] accInv p d₀ S' := by
  have hr : Γ ⊢[PRAAx] rOf S ≐ rOf S' := congrFstT (congrFstT h)
  have hd : Γ ⊢[PRAAx] dOf S ≐ dOf S' := congrSndT (congrFstT h)
  have hc : Γ ⊢[PRAAx] cOf S ≐ cOf S' := congrSndT h
  exact .andI ((congrAdd hr hc).eqSymm.eqTrans (Prf.andE₁ hi))
    (lt_congr hd (congrAp2 powF hr (.eqRefl p)) (Prf.andE₂ hi))

theorem subst_four_fun {m : Nat} (σ : Fin k → PTm m) (a b c d : PTm k) :
    (fun i => Syn.subst σ (four a b c d i)) =
      four (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ c) (Syn.subst σ d) := by
  funext i
  fin_cases i <;> rfl

/-! ## The budget within one degree -/

/-- Variables of the environment `W = (p, j, d, w)`. Within the degree `t + 1`, the partial sums
of the packet stay at most the charged degree. -/
theorem budget_inner {W : Fin 4 → PTm k} {t A : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) (W 0))
    (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode (W 0))) (hw : Γ ⊢[PRAAx] lt (W 3) (pw (W 0) (W 2)))
    (hA : Γ ⊢[PRAAx] le A (pw (W 0) (succ t)))
    (h0 : Γ ⊢[PRAAx] accInv (W 0) (W 2) (outAt (W 0) (W 2) (W 3) t) ⋏
      le (aggAt .total fsBody t W) (cOf (outAt (W 0) (W 2) (W 3) t))) :
    Γ ⊢[PRAAx] accInv (W 0) (W 2) (inAt (W 0) (succ t) (outAt (W 0) (W 2) (W 3) t) A) ⋏
      le (aggAt .total fsBody t W + succ t * aggAt .total fsInner A (Fin.cases t W))
        (cOf (inAt (W 0) (succ t) (outAt (W 0) (W 2) (W 3) t) A)) := by
  let sh : PTm k → PTm (k + 1) := Syn.shift
  let ws : Fin 5 → PTm (k + 1) := fun l => sh (Fin.cases (motive := fun _ => PTm k) t W l)
  let S₀ : PTm (k + 1) := outAt (sh (W 0)) (sh (W 2)) (sh (W 3)) (sh t)
  let P : Fm PTm (k + 1) :=
    accInv (sh (W 0)) (sh (W 2)) (inAt (sh (W 0)) (succ (sh t)) S₀ (var 0)) ⋏
      le (sh (aggAt .total fsBody t W) + succ (sh t) * aggAt .total fsInner (var 0) ws)
        (cOf (inAt (sh (W 0)) (succ (sh t)) S₀ (var 0)))
  have hP : P.QF := ⟨⟨trivial, lt_QF _ _⟩, le_QF _ _⟩
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, sh, ws, S₀, aggAt, Fm.subst_and, ↓subst_accInv, subst_le, cOf, subst_sndT, PTm.subst_add,
      PTm.subst_mul, ↓subst_inAt, ↓subst_outAt, subst_cases_app, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
      Syn.inst_zero, Syn.subst_inst_shift]
    have hin := in_zero (Γ := Γ) (W 0) (succ t) (outAt (W 0) (W 2) (W 3) t)
    refine .andI (acc_congr hin.eqSymm (Prf.andE₁ h0)) ?_
    refine le_congr ?_ (congrSndT hin.eqSymm) (Prf.andE₂ h0)
    exact ((congrAdd (.eqRefl _) ((congrMul (.eqRefl _) (agg_zero_total fsInner _)).eqTrans (mul_zero _))).eqTrans
      (add_zero _)).eqSymm
  have step : P :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift A) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, sh, ws, S₀, aggAt, Fm.subst_and, ↓subst_accInv, subst_le, cOf, subst_sndT, PTm.subst_add,
      PTm.subst_mul, ↓subst_inAt, ↓subst_outAt, subst_cases_app, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
      Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift A) :: P :: Γ.map Fm.shift
    let S : PTm (k + 1) := inAt (sh (W 0)) (succ (sh t)) S₀ (var 0)
    have ih : Δ ⊢[PRAAx] P := Prf.hyp1
    have hacc : Δ ⊢[PRAAx] accInv (sh (W 0)) (sh (W 2)) S := Prf.andE₁ ih
    have hle : Δ ⊢[PRAAx] le (sh (aggAt .total fsBody t W) + succ (sh t) * aggAt .total fsInner (var 0) ws)
        (cOf S) := Prf.andE₂ ih
    have hAs := Order.shift_le hA
    rw [shf_pw, shift_succ''] at hAs
    have ha : Δ ⊢[PRAAx] lt (var 0) (pw (sh (W 0)) (succ (sh t))) := lt_of_lt_of_le Prf.hyp0 hAs.wk.wk
    have hp2s : Δ ⊢[PRAAx] le (num 2) (sh (W 0)) := (shift_two_le hp2).wk.wk
    have hstep := acc_step hp2s ha hacc
    have hsucc := in_succ (Γ := Δ) (sh (W 0)) (succ (sh t)) S₀ (var 0)
    have hacc' : Δ ⊢[PRAAx] accInv (sh (W 0)) (sh (W 2)) (inAt (sh (W 0)) (succ (sh t)) S₀ (succ (var 0))) :=
      acc_congr hsucc.eqSymm (Prf.andE₁ hstep)
    -- The new term of the inner sum.
    have hagg : Δ ⊢[PRAAx] aggAt .total fsInner (succ (var 0)) ws ≐
        aggAt .total fsInner (var 0) ws + innerVal ws (var 0) :=
      (agg_sum_succ fsInner (var 0) ws).eqTrans (congrAdd (.eqRefl _) (readFsInner (var 0) ws))
    have hs1 : Δ ⊢[PRAAx] succ (sh t) ≐ sh t + num 1 := succ_eq_add_one' (.eqRefl _)
    have hτ : Δ ⊢[PRAAx] innerVal ws (var 0) ≐
        app PacketPolynomial.irred (three (sh (W 0)) (succ (sh t)) (var 0)) *
          app PacketPolynomial.divides (five (sh (W 0)) (succ (sh t)) (var 0) (sh (W 2)) (sh (W 3))) :=
      congrMul (irred_congr hs1.eqSymm) (divides_congr_e hs1.eqSymm)
    have hτle : Δ ⊢[PRAAx] le (app PacketPolynomial.irred (three (sh (W 0)) (succ (sh t)) (var 0)) *
        app PacketPolynomial.divides (five (sh (W 0)) (succ (sh t)) (var 0) (sh (W 2)) (sh (W 3)))) (succ zero) :=
      le_congr (.eqRefl _) (one_mul _) (Common.mul_le_mul (irred_le_one _ _ _) (divides_le_one _ _ _ _ _))
    have hcS : Δ ⊢[PRAAx] cOf (inAt (sh (W 0)) (succ (sh t)) S₀ (succ (var 0))) ≐
        cOf S + chg (sh (W 0)) (succ (sh t)) (var 0) S * succ (sh t) :=
      (congrSndT hsucc).eqTrans (Prf.andE₂ hstep)
    refine .andI hacc' ?_
    refine .orE (bit_cases hτle) ?_ ?_
    · -- The term is `0`: the sum does not grow, the charge does not fall.
      have h0' : ((app PacketPolynomial.irred (three (sh (W 0)) (succ (sh t)) (var 0)) *
          app PacketPolynomial.divides (five (sh (W 0)) (succ (sh t)) (var 0) (sh (W 2)) (sh (W 3))) ≐ zero) :: Δ)
          ⊢[PRAAx] _ ≐ zero := Prf.hyp0
      have hL : ((app PacketPolynomial.irred (three (sh (W 0)) (succ (sh t)) (var 0)) *
          app PacketPolynomial.divides (five (sh (W 0)) (succ (sh t)) (var 0) (sh (W 2)) (sh (W 3))) ≐ zero) :: Δ)
          ⊢[PRAAx] sh (aggAt .total fsBody t W) + succ (sh t) * aggAt .total fsInner (succ (var 0)) ws ≐
            sh (aggAt .total fsBody t W) + succ (sh t) * aggAt .total fsInner (var 0) ws :=
        congrAdd (.eqRefl _) (congrMul (.eqRefl _)
          (hagg.wk.eqTrans ((congrAdd (.eqRefl _) (hτ.wk.eqTrans h0')).eqTrans (add_zero _))))
      exact le_congr hL.eqSymm hcS.wk.eqSymm (le_trans hle.wk (le_add_right _ _))
    · -- The term is `1`: an accepted label, which survives to its position, so the scan charges it.
      let Δ' : List (Fm PTm (k + 1)) :=
        (app PacketPolynomial.irred (three (sh (W 0)) (succ (sh t)) (var 0)) *
          app PacketPolynomial.divides (five (sh (W 0)) (succ (sh t)) (var 0) (sh (W 2)) (sh (W 3))) ≐ succ zero) :: Δ
      have h1 : Δ' ⊢[PRAAx] app PacketPolynomial.irred (three (sh (W 0)) (succ (sh t)) (var 0)) *
          app PacketPolynomial.divides (five (sh (W 0)) (succ (sh t)) (var 0) (sh (W 2)) (sh (W 3))) ≐ succ zero :=
        Prf.hyp0
      have h1' := le_congr (.eqRefl _) h1.eqSymm (le_refl (succ zero))
      have hirr : Δ' ⊢[PRAAx] le (succ zero) (app PacketPolynomial.irred (three (sh (W 0)) (succ (sh t)) (var 0))) :=
        one_le_left h1'
      have hdivF : Δ' ⊢[PRAAx]
          app PacketPolynomial.divides (five (sh (W 0)) (succ (sh t)) (var 0) (sh (W 2)) (sh (W 3))) ≐ succ zero :=
        right_eq_one (divides_le_one _ _ _ _ _) h1'
      have hsurv := surv_outer (shift_two_le hp2).wk.wk.wk (shift_prime hpc).wk.wk.wk (shift_lt_pw hw).wk.wk.wk
        ha.wk hirr hdivF
      have hchg : Δ' ⊢[PRAAx] chg (sh (W 0)) (succ (sh t)) (var 0) S ≐ succ zero :=
        (congrMul (le_antisymm (irred_le_one _ _ _) hirr) (Prf.andE₂ hsurv)).eqTrans (one_mul _)
      have hL : Δ' ⊢[PRAAx] sh (aggAt .total fsBody t W) + succ (sh t) * aggAt .total fsInner (succ (var 0)) ws ≐
          sh (aggAt .total fsBody t W) + succ (sh t) * aggAt .total fsInner (var 0) ws + succ (sh t) := by
        refine (congrAdd (.eqRefl _) (congrMul (.eqRefl _)
          (hagg.wk.eqTrans (congrAdd (.eqRefl _) (hτ.wk.eqTrans h1))))).eqTrans ?_
        apply deriveNat; ipra_simps; ring
      have hR : Δ' ⊢[PRAAx] cOf (inAt (sh (W 0)) (succ (sh t)) S₀ (succ (var 0))) ≐ cOf S + succ (sh t) :=
        hcS.wk.eqTrans (congrAdd (.eqRefl _) ((congrMul hchg (.eqRefl _)).eqTrans (one_mul _)))
      exact le_congr hL.eqSymm hR.eqSymm (add_le_add_right _ hle.wk)
  have h := qfIndAtMost (P := P) (le_refl A) hP base step
  simp only [P, sh, ws, S₀, aggAt, Fm.subst_and, ↓subst_accInv, subst_le, cOf, subst_sndT, PTm.subst_add,
    PTm.subst_mul, ↓subst_inAt, ↓subst_outAt, subst_cases_app, ConciseIPRA.PTm.subst_succ, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] at h
  exact h

/-! ## The budget over all degrees -/

theorem budget_outer {W : Fin 4 → PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) (W 0))
    (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode (W 0))) (hw : Γ ⊢[PRAAx] lt (W 3) (pw (W 0) (W 2))) :
    Γ ⊢[PRAAx] accInv (W 0) (W 2) (outAt (W 0) (W 2) (W 3) (W 2)) ⋏
      le (aggAt .total fsBody (W 2) W) (cOf (outAt (W 0) (W 2) (W 3) (W 2))) := by
  let sh : PTm k → PTm (k + 1) := Syn.shift
  let ws : Fin 4 → PTm (k + 1) := fun l => sh (W l)
  let Q : Fm PTm (k + 1) :=
    accInv (sh (W 0)) (sh (W 2)) (outAt (sh (W 0)) (sh (W 2)) (sh (W 3)) (var 0)) ⋏
      le (aggAt .total fsBody (var 0) ws) (cOf (outAt (sh (W 0)) (sh (W 2)) (sh (W 3)) (var 0)))
  have hQ : Q.QF := ⟨⟨trivial, lt_QF _ _⟩, le_QF _ _⟩
  have base : Γ ⊢[PRAAx] Q.subst (Syn.inst zero) := by
    simp only [Q, sh, ws, aggAt, Fm.subst_and, ↓subst_accInv, subst_le, cOf, subst_sndT, ↓subst_outAt,
      subst_cases_app, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    have ho := out_zero (Γ := Γ) (W 0) (W 2) (W 3)
    refine .andI (acc_congr ho.eqSymm (.andI ((congrAdd (r_mk _ _ _) (c_mk _ _ _)).eqTrans (add_zero _))
      (lt_congr (d_mk _ _ _).eqSymm (congrAp2 powF (r_mk _ _ _).eqSymm (.eqRefl _)) hw))) ?_
    exact le_congr (agg_zero_total fsBody _).eqSymm (.eqRefl _) (zero_le _)
  have step : Q :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift (W 2)) ⟶ Q.subst (Syn.repl (succ (var 0))) := by
    simp only [Q, sh, ws, aggAt, Fm.subst_and, ↓subst_accInv, subst_le, cOf, subst_sndT, ↓subst_outAt,
      subst_cases_app, ConciseIPRA.PTm.subst_succ, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift (W 2)) :: Q :: Γ.map Fm.shift
    have ih : Δ ⊢[PRAAx] Q := Prf.hyp1
    have hin := budget_inner (W := ws) (t := var 0) (A := pw (sh (W 0)) (succ (var 0)))
      (shift_two_le hp2).wk.wk (shift_prime hpc).wk.wk (shift_lt_pw hw).wk.wk (le_refl _) ih
    have ho := out_succ (Γ := Δ) (sh (W 0)) (sh (W 2)) (sh (W 3)) (var 0)
    refine .andI (acc_congr ho.eqSymm (Prf.andE₁ hin)) ?_
    have hagg : Δ ⊢[PRAAx] aggAt .total fsBody (succ (var 0)) ws ≐
        aggAt .total fsBody (var 0) ws + fsVal ws (var 0) :=
      (agg_sum_succ fsBody (var 0) ws).eqTrans (congrAdd (.eqRefl _) (readFs (var 0) ws))
    exact le_trans (le_congr hagg.eqSymm (.eqRefl _) (add_le_add_left _ (fs_term_le (var 0) ws)))
      (le_congr (.eqRefl _) (congrSndT ho.eqSymm) (Prf.andE₂ hin))
  have h := qfIndAtMost (P := Q) (le_refl (W 2)) hQ base step
  simp only [Q, sh, ws, aggAt, Fm.subst_and, ↓subst_accInv, subst_le, cOf, subst_sndT, ↓subst_outAt,
    subst_cases_app, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h
  exact h

/-! ## The budget and `factorWordBound` -/

/-- At a prime `p` and for a monic `F = (d, w)`, `factorSum(p, j, d, w) ≤ d`. -/
theorem factor_budget {p j d w : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p)) (hw : Γ ⊢[PRAAx] lt w (pw p d)) :
    Γ ⊢[PRAAx] le (app PacketPolynomial.factorSum (four p j d w)) d := by
  have hb := budget_outer (W := four p j d w) hp2 hpc hw
  have hread : Γ ⊢[PRAAx] app PacketPolynomial.factorSum (four p j d w) ≐
      aggAt .total fsBody d (four p j d w) :=
    readAgg (Γ := Γ) .total "t" fsBody (readVar _ _)
  have hacc : Γ ⊢[PRAAx] accInv p d (outAt p d w d) := Prf.andE₁ hb
  have hcd : Γ ⊢[PRAAx] le (cOf (outAt p d w d)) d :=
    le_congr (.eqRefl _) (Prf.andE₁ hacc) (le_add_left _ _)
  exact le_trans (le_congr hread.eqSymm (.eqRefl _) (Prf.andE₂ hb)) hcd

/-- `factorWordBound`, derived in the empty context. -/
theorem factor_word_bound : ([] : List (Fm PTm 3)) ⊢[PRAAx] factorWordBound := by
  refine .impI (.impI (.impI (.impI ?_)))
  let C : List (Fm PTm 3) :=
    [le (succ zero) (var 2), le (succ zero) (var 0), le (num 2) (var 1), primeTest]
  have hm : C ⊢[PRAAx] le (succ zero) (var 2) := Prf.hyp0
  have hp2 : C ⊢[PRAAx] le (num 2) (var 1) := hyp2
  have hpc : C ⊢[PRAAx] le (succ zero) (ap1 primeCode (var 1)) := hyp2.wk
  have hp1 : C ⊢[PRAAx] le (succ zero) (var 1) := le_trans le_one_two hp2
  have hw : C ⊢[PRAAx] lt (monus (var 1) (succ zero)) (pw (var 1) (var 2)) :=
    lt_of_lt_of_le (Common.monus_succ_lt (var 1) zero (Order.zero_lt_of_eq_succ (Common.pos_of_one_le hp1)))
      (le_base_pw hm)
  exact factor_budget hp2 hpc hw

/-! ## The endpoint -/

/-- The closed judgment from the two ratio bounds for `n > K(m)²` alone. -/
theorem grh_of_ratio_bounds_wide
    (forward : ([] : List (Fm PTm 2)) ⊢[PRAAx] largeRange ⟶ ratioForward)
    (backward : ([] : List (Fm PTm 2)) ⊢[PRAAx] largeRange ⟶ ratioBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_word_and_ratio_bounds_wide factor_word_bound forward backward

/-- The same from classical-PRA derivations of the two quantifier-free ratio bounds. -/
theorem grh_of_classical_ratio_bounds_wide
    (forward : ([] : List (Fm PTm 2)) ⊢[CPRAAx] largeRange ⟶ ratioForward)
    (backward : ([] : List (Fm PTm 2)) ⊢[CPRAAx] largeRange ⟶ ratioBackward) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] RiemannIPRA.GRH :=
  grh_of_ratio_bounds_wide (qf_conservative ⟨lt_QF _ _, le_QF _ _⟩ forward)
    (qf_conservative ⟨lt_QF _ _, le_QF _ _⟩ backward)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
