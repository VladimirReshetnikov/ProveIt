import IPRADerivations.AnalyticNumberTheory.GRH.InverseStep

/-!
# GRH in iPRA, step 38: the Bézout rows of two distinct accepted irreducible labels

Step (c) of the plan for `factorWordBound`. For a prime `p` (the packet's test
`primeCode(p) ≥ 1`) and two distinct accepted irreducible monic labels `H = (e, Dh)`, `G = (g, Dg)`,
`e ≥ 1`, at a working width `N ≥ e + (e + 1) + (g + 1)` this module derives

    U · G + V · H = 1      (words modulo `p` of length `N`, `U < p^e`)        (`bezout_rows`)

with explicit primitive recursive `U`, `V`. It is the report's bounded inverse search
(formal chapter, `frm:bezout-supplier`) with its least-degree argument run as a descent:

* `idxAt t` iterates the step of `GRH/InverseStep` from the multiplier `1`: a residue of
  degree `0` is kept, otherwise the multiplier moves to `n'`, whose residue has smaller degree
  (`idx_succ`);
* the invariant `invAt` (the residue is nonzero, and its degree is `0` or at most `e − 1 − t`)
  holds at `t = 0` (`res_one_ne`: `G rem H ≠ 0`, by irreducibility and distinctness) and is kept
  by each step, by quantifier-free induction (`invariant`);
* at `t = e` the degree is `0`, so the scaled multiplier `U` has residue `1`, and the quotient
  gives `V`.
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

/-! ## Substitution through the step -/

section
variable {m : Nat} (σ : Fin k → PTm m)

theorem subst_fullWord (p d D : PTm k) :
    Syn.subst σ (fullWord p d D) = fullWord (Syn.subst σ p) (Syn.subst σ d) (Syn.subst σ D) := by
  simp only [fullWord, Foundations.RuntimeWordAppend.append, PTm.subst_add, PTm.subst_mul, pw, subst_ap2,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

theorem subst_rmod (p N d D A : PTm k) :
    Syn.subst σ (rmod p N d D A) =
      rmod (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ d) (Syn.subst σ D) (Syn.subst σ A) := by
  simp only [rmod, subst_remAt, PTm.subst_monus]

theorem subst_qmod (p N d D A : PTm k) :
    Syn.subst σ (qmod p N d D A) =
      qmod (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ d) (Syn.subst σ D) (Syn.subst σ A) := by
  simp only [qmod, divQuot, Foundations.FiniteSetExponential.code, pack6, subst_ap2, subst_pairT,
    ConciseIPRA.PTm.subst_zero, PTm.subst_monus]

theorem subst_wdeg (p w N : PTm k) :
    Syn.subst σ (wdeg p w N) = wdeg (Syn.subst σ p) (Syn.subst σ w) (Syn.subst σ N) := by
  simp only [wdeg, topGap, Search.mu, PTm.subst_monus, ConciseIPRA.PTm.subst_succ, subst_ap2, subst_pairT]

theorem subst_coef (p w j : PTm k) :
    Syn.subst σ (coef p w j) = coef (Syn.subst σ p) (Syn.subst σ w) (Syn.subst σ j) := by
  simp only [coef, rem, quo, pw, subst_ap2]

theorem subst_inv (c q : PTm k) :
    Syn.subst σ (PowerResidue.inv c q) = PowerResidue.inv (Syn.subst σ c) (Syn.subst σ q) := by
  simp only [PowerResidue.inv, PowerResidue.bS, PowerResidue.bT, PowerResidue.bC, Bezout.subst_cur, subst_eqb, gcd,
    subst_ex2, PTm.subst_add, PTm.subst_mul, PTm.subst_monus, PTm.subst_pred, ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]

theorem subst_scl (p e α : PTm k) :
    Syn.subst σ (scl p e α) = scl (Syn.subst σ p) (Syn.subst σ e) (Syn.subst σ α) := by
  simp only [scl, sdeg, subst_inv, subst_coef, subst_wdeg]

theorem subst_resA (p N e Dh g Dg n : PTm k) :
    Syn.subst σ (resA p N e Dh g Dg n) =
      resA (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ e) (Syn.subst σ Dh) (Syn.subst σ g) (Syn.subst σ Dg)
        (Syn.subst σ n) := by
  simp only [resA, pmul, subst_rmod, subst_four, subst_fullWord]

theorem subst_degD (p N e Dh g Dg n : PTm k) :
    Syn.subst σ (degD p N e Dh g Dg n) =
      degD (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ e) (Syn.subst σ Dh) (Syn.subst σ g) (Syn.subst σ Dg)
        (Syn.subst σ n) := by
  simp only [degD, sdeg, subst_wdeg, subst_resA]

theorem subst_monD (p N e Dh g Dg n : PTm k) :
    Syn.subst σ (monD p N e Dh g Dg n) =
      monD (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ e) (Syn.subst σ Dh) (Syn.subst σ g) (Syn.subst σ Dg)
        (Syn.subst σ n) := by
  simp only [monD, nrm, psmul, subst_four, subst_scl, subst_resA]

theorem subst_mulM (p N e Dh g Dg n : PTm k) :
    Syn.subst σ (mulM p N e Dh g Dg n) =
      mulM (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ e) (Syn.subst σ Dh) (Syn.subst σ g) (Syn.subst σ Dg)
        (Syn.subst σ n) := by
  simp only [mulM, psmul, subst_four, subst_scl, subst_resA]

theorem subst_lowD (p N e Dh g Dg n : PTm k) :
    Syn.subst σ (lowD p N e Dh g Dg n) =
      lowD (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ e) (Syn.subst σ Dh) (Syn.subst σ g) (Syn.subst σ Dg)
        (Syn.subst σ n) := by
  simp only [lowD, rem, pw, subst_ap2, subst_monD, subst_degD]

theorem subst_quoS (p N e Dh g Dg n : PTm k) :
    Syn.subst σ (quoS p N e Dh g Dg n) =
      quoS (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ e) (Syn.subst σ Dh) (Syn.subst σ g) (Syn.subst σ Dg)
        (Syn.subst σ n) := by
  simp only [quoS, subst_qmod, subst_degD, subst_lowD, subst_fullWord]

theorem subst_nextN (p N e Dh g Dg n : PTm k) :
    Syn.subst σ (nextN p N e Dh g Dg n) =
      nextN (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ e) (Syn.subst σ Dh) (Syn.subst σ g) (Syn.subst σ Dg)
        (Syn.subst σ n) := by
  simp only [nextN, pneg, psmul, pmul, mulM, resA, subst_rmod, subst_four, PTm.subst_monus,
    ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, subst_quoS, subst_scl, subst_fullWord]

end

/-! ## The iteration -/

/-- Keep a multiplier whose residue has degree `0`, otherwise take the next one. -/
abbrev stepN (p N e Dh g Dg n : PTm k) : PTm k :=
  eqb (degD p N e Dh g Dg n) zero * n + monus (succ zero) (eqb (degD p N e Dh g Dg n) zero) * nextN p N e Dh g Dg n

theorem subst_stepN {m : Nat} (σ : Fin k → PTm m) (p N e Dh g Dg n : PTm k) :
    Syn.subst σ (stepN p N e Dh g Dg n) =
      stepN (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ e) (Syn.subst σ Dh) (Syn.subst σ g) (Syn.subst σ Dg)
        (Syn.subst σ n) := by
  simp only [stepN, degD, sdeg, wdeg, topGap, Search.mu, PTm.subst_add, PTm.subst_mul, PTm.subst_monus,
    subst_eqb, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, subst_ap2, subst_pairT, subst_resA,
    subst_nextN]

/-- The step term. Variables: `0 = t`, `1 = n`, then `p, N, e, Dh, g, Dg`. -/
abbrev iterStep : PTm 8 := stepN (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 1)

/-- The multiplier after `t` steps, from `1`. -/
def iterF : PR 7 := recDef (succ zero) iterStep

abbrev idxAt (p N e Dh g Dg t : PTm k) : PTm k := app iterF (Fin.cases t (six p N e Dh g Dg))

theorem subst_idxAt {m : Nat} (σ : Fin k → PTm m) (p N e Dh g Dg t : PTm k) :
    Syn.subst σ (idxAt p N e Dh g Dg t) =
      idxAt (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ e) (Syn.subst σ Dh) (Syn.subst σ g) (Syn.subst σ Dg)
        (Syn.subst σ t) := by
  show Syn.subst σ (app iterF _) = app iterF _
  rw [ConciseIPRA.PTm.subst_app]
  congr 1
  funext i
  refine Fin.cases rfl (fun i => ?_) i
  fin_cases i <;> rfl

theorem idx_zero (p N e Dh g Dg : PTm k) : Γ ⊢[PRAAx] idxAt p N e Dh g Dg zero ≐ succ zero := by
  have h := rec_zero (Γ := Γ) (succ zero : PTm 6) iterStep (six p N e Dh g Dg)
  simp only [ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero] at h
  exact h

theorem idx_succ (p N e Dh g Dg t : PTm k) :
    Γ ⊢[PRAAx] idxAt p N e Dh g Dg (succ t) ≐ stepN p N e Dh g Dg (idxAt p N e Dh g Dg t) := by
  have h := rec_succ (Γ := Γ) (succ zero : PTm 6) iterStep t (six p N e Dh g Dg)
  simp only [iterStep, subst_stepN, Syn.subst_var] at h
  exact h

/-! ## Congruences and small facts -/

theorem resA_congr {p N e Dh g Dg n n' : PTm k} (h : Γ ⊢[PRAAx] n ≐ n') :
    Γ ⊢[PRAAx] resA p N e Dh g Dg n ≐ resA p N e Dh g Dg n' := by
  have c := Prf.eqCongr1
    (resA (Syn.shift p) (Syn.shift N) (Syn.shift e) (Syn.shift Dh) (Syn.shift g) (Syn.shift Dg) (var 0)) h
  simp only [subst_resA, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at c
  exact c

theorem degD_congr {p N e Dh g Dg n n' : PTm k} (h : Γ ⊢[PRAAx] n ≐ n') :
    Γ ⊢[PRAAx] degD p N e Dh g Dg n ≐ degD p N e Dh g Dg n' := by
  have c := Prf.eqCongr1
    (degD (Syn.shift p) (Syn.shift N) (Syn.shift e) (Syn.shift Dh) (Syn.shift g) (Syn.shift Dg) (var 0)) h
  simp only [subst_degD, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at c
  exact c

/-- A nonzero word below `p^s`, `s ≤ e`, has degree below `s`. -/
theorem deg_lt_of_lt {p X s e : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hX : Γ ⊢[PRAAx] lt X (pw p s))
    (hse : Γ ⊢[PRAAx] le s e) (hne : Γ ⊢[PRAAx] neg (X ≐ zero)) : Γ ⊢[PRAAx] lt (wdeg p X e) s := by
  have hg := ne_zero_gap hp (lt_of_lt_of_le hX (pw_le_pw_exp hp hse)) hne
  exact .orE (lt_or_le (wdeg p X e) s) Prf.hyp0
    (.botE _ (.impE (deg_top hg).wk (coef_high_zero hp.wk hX.wk Prf.hyp0)))

theorem one_le_of_ne {x : PTm k} (h : Γ ⊢[PRAAx] neg (x ≐ zero)) : Γ ⊢[PRAAx] le (succ zero) x :=
  .orE (zero_or_succ x) (.botE _ (.impE h.wk Prf.hyp0)) (Order.zero_lt_of_eq_succ Prf.hyp0)

theorem shf_three (f : PR 3) (a b c : PTm k) :
    Syn.shift (app f (three a b c)) = app f (three (Syn.shift a) (Syn.shift b) (Syn.shift c)) := by
  show Syn.subst _ (app f _) = _
  rw [ConciseIPRA.PTm.subst_app]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The lower word of a monic: `fullWord p d D rem p^{d'} = D` for `d = d'`, `D < p^d`. -/
theorem low_of_full {p d d' D : PTm k} (hp : Γ ⊢[PRAAx] le (succ zero) p) (hD : Γ ⊢[PRAAx] lt D (pw p d))
    (hdd : Γ ⊢[PRAAx] d ≐ d') : Γ ⊢[PRAAx] rem (fullWord p d D) (pw p d') ≐ D := by
  have hP := Common.pos_of_one_le (pw_one_le hp d')
  have hw : Γ ⊢[PRAAx] pw p d ≐ pw p d' := congrAp2 powF hdd (.eqRefl p)
  have e : Γ ⊢[PRAAx] fullWord p d D ≐ D + pw p d' * succ zero :=
    show Γ ⊢[PRAAx] D + succ zero * pw p d ≐ D + pw p d' * succ zero from
      congrAdd (.eqRefl _) ((mul_comm _ _).eqTrans (congrMul hw (.eqRefl _)))
  exact (congrAp2 remF e (.eqRefl _)).eqTrans ((Prf.andE₂ (Division.div_mod_add_mul hP)).eqTrans
    (Prf.andE₂ (Division.div_mod_of_lt hP (lt_congr (.eqRefl _) hw hD))))

/-! ## The first residue -/

/-- `G rem H ≠ 0` for distinct accepted irreducible labels. -/
theorem res_one_ne {p N e Dh g Dg : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hDh : Γ ⊢[PRAAx] lt Dh (pw p e)) (hDg : Γ ⊢[PRAAx] lt Dg (pw p g))
    (hN : Γ ⊢[PRAAx] le (e + succ e + succ g) N) (he1 : Γ ⊢[PRAAx] le (succ zero) e)
    (hirrG : Γ ⊢[PRAAx] le (succ zero) (app PacketPolynomial.irred (three p g Dg)))
    (hdist : Γ ⊢[PRAAx] neg ((e ≐ g) ⋏ (Dh ≐ Dg))) :
    Γ ⊢[PRAAx] neg (resA p N e Dh g Dg (succ zero) ≐ zero) := by
  refine .impI ?_
  let Δ : List (Fm PTm k) := (resA p N e Dh g Dg (succ zero) ≐ zero) :: Γ
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hN1 : Γ ⊢[PRAAx] le (e + succ e) N := le_trans (le_add_right _ _) hN
  have heN : Γ ⊢[PRAAx] le e N := le_trans (le_add_right _ _) hN1
  have heg1 : Γ ⊢[PRAAx] le (e + succ g) N :=
    le_trans (le_congr (.eqRefl _) (by ipra_ring) (le_add_right (e + succ g) (succ e))) hN
  have hgN : Γ ⊢[PRAAx] lt g N := le_trans (le_add_left (succ g) e) heg1
  have hG := full_lt hp2 hDg
  have hGN : Γ ⊢[PRAAx] lt (fullWord p g Dg) (pw p N) := lt_of_lt_of_le hG (pw_le_pw_exp hp hgN)
  -- `G rem H = 0`, so `G = Q · H`.
  have hr0 : Δ ⊢[PRAAx] rmod p N e Dh (fullWord p g Dg) ≐ zero :=
    (remAt_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _) (pmul_one_left p N _ hp2 hGN).wk.eqSymm
      (.eqRefl _)).eqTrans Prf.hyp0
  have hQG : Δ ⊢[PRAAx] pmul p N (qmod p N e Dh (fullWord p g Dg)) (fullWord p e Dh) ≐ fullWord p g Dg :=
    (padd_zero_right _ _ hp.wk (pmul_lt _ _ _ _ hp.wk)).eqSymm.eqTrans ((padd_comm _ _ hp.wk _ _).eqTrans
      ((four_congr addProg (.eqRefl _) (.eqRefl _) hr0.eqSymm (.eqRefl _)).eqTrans (msplit hp2 hDh heN _ hGN).wk))
  have hQ : Γ ⊢[PRAAx] lt (qmod p N e Dh (fullWord p g Dg)) (pw p (succ g)) :=
    qmod_small hp2 hDh heN heg1 (lt_of_lt_of_le hG (pw_le_pw_exp hp (le_add_left _ _)))
  have hwN : Γ ⊢[PRAAx] le (succ g + e) N := le_congr (add_comm _ _) (.eqRefl _) heg1
  refine .orE (lt_or_le e g) ?_ ?_
  · -- `e < g`: `H` is a proper monic factor of the irreducible `G`.
    let Δ' : List (Fm PTm k) := lt e g :: Δ
    have heg : Δ' ⊢[PRAAx] lt e g := Prf.hyp0
    have hQfull := cofactor_full hp2.wk.wk hDh.wk.wk hDg.wk.wk (le_of_lt heg) hgN.wk.wk hQ.wk.wk hwN.wk.wk
      (Order.succ_le_succ (Common.monus_le_self _ _)) hQG.wk
    have hprod : Δ' ⊢[PRAAx] pmul p N (fullWord p e Dh)
        (fullWord p (monus g e) (rem (qmod p N e Dh (fullWord p g Dg)) (pw p (monus g e)))) ≐ fullWord p g Dg :=
      (four_congr mulProg (.eqRefl _) (.eqRefl _) (.eqRefl _) hQfull.eqSymm).eqTrans
        ((pmul_comm _ _ _ _ hp.wk.wk).eqTrans hQG.wk)
    exact no_proper_factor hp2.wk.wk hirrG.wk.wk hDh.wk.wk (rem_pw_lt hp.wk.wk) hDg.wk.wk he1.wk.wk heg
      hgN.wk.wk hprod
  · refine .orE (lt_or_eq_of_le Prf.hyp0) ?_ ?_
    · -- `g < e`: `G` is its own residue, and `G ≥ p^g ≥ 1`.
      let Δ' : List (Fm PTm k) := lt g e :: le g e :: Δ
      have hGe : Δ' ⊢[PRAAx] lt (fullWord p g Dg) (pw p e) := lt_of_lt_of_le hG.wk.wk.wk (pw_le_pw_exp hp.wk.wk.wk Prf.hyp0)
      have hG0 : Δ' ⊢[PRAAx] fullWord p g Dg ≐ zero := (rmod_low hp2.wk.wk.wk hDh.wk.wk.wk heN.wk.wk.wk hGe).eqSymm.eqTrans hr0.wk.wk
      have hle : Δ' ⊢[PRAAx] le (pw p g) (fullWord p g Dg) :=
        le_of_eq_add (d := Dg) (show Δ' ⊢[PRAAx] Dg + succ zero * pw p g ≐ pw p g + Dg by ipra_ring)
      exact lt_irrefl _ _ (le_congr (.eqRefl _) hG0 (le_trans (pw_one_le hp.wk.wk.wk g) hle))
    · -- `g = e`: the cofactor is `1`, so `G = H`, against distinctness.
      let Δ' : List (Fm PTm k) := (g ≐ e) :: le g e :: Δ
      have hge : Δ' ⊢[PRAAx] g ≐ e := Prf.hyp0
      have hQfull := cofactor_full hp2.wk.wk.wk hDh.wk.wk.wk hDg.wk.wk.wk (le_congr hge (.eqRefl _) (le_refl g))
        hgN.wk.wk.wk hQ.wk.wk.wk hwN.wk.wk.wk (Order.succ_le_succ (Common.monus_le_self _ _)) hQG.wk.wk
      have hm0 : Δ' ⊢[PRAAx] monus g e ≐ zero := (congrMonus hge (.eqRefl _)).eqTrans (monus_self e)
      have hp0 : Δ' ⊢[PRAAx] pw p (monus g e) ≐ succ zero := (congrAp2 powF hm0 (.eqRefl p)).eqTrans (pw_zero p)
      have hQ1 : Δ' ⊢[PRAAx] qmod p N e Dh (fullWord p g Dg) ≐ succ zero := by
        have hf : Δ' ⊢[PRAAx] qmod p N e Dh (fullWord p g Dg) ≐
            rem (qmod p N e Dh (fullWord p g Dg)) (pw p (monus g e)) + succ zero * pw p (monus g e) := hQfull
        exact hf.eqTrans ((congrAdd ((congrAp2 remF (.eqRefl _) hp0).eqTrans (rem_one _)) (congrMul (.eqRefl _) hp0)).eqTrans
          ((zero_add _).eqTrans (one_mul _)))
      have hHN : Γ ⊢[PRAAx] lt (fullWord p e Dh) (pw p N) :=
        lt_of_lt_of_le (full_lt hp2 hDh) (pw_le_pw_exp hp (le_trans (le_add_left (succ e) e) hN1))
      have hGH : Δ' ⊢[PRAAx] fullWord p g Dg ≐ fullWord p e Dh :=
        hQG.wk.wk.eqSymm.eqTrans ((four_congr mulProg (.eqRefl _) (.eqRefl _) hQ1 (.eqRefl _)).eqTrans
          (pmul_one_left p N _ hp2.wk.wk.wk hHN.wk.wk.wk))
      have hD : Δ' ⊢[PRAAx] Dh ≐ Dg :=
        (low_of_full hp.wk.wk.wk hDh.wk.wk.wk (.eqRefl e)).eqSymm.eqTrans
          ((congrAp2 remF hGH.eqSymm (.eqRefl _)).eqTrans (low_of_full hp.wk.wk.wk hDg.wk.wk.wk hge))
      exact .impE hdist.wk.wk.wk (.andI hge.eqSymm hD)

/-! ## The invariant -/

/-- The residue of `n` is nonzero, of degree `0` or of degree at most `e − 1 − t`. -/
abbrev invAt (p N e Dh g Dg n t : PTm k) : Fm PTm k :=
  lt n (pw p e) ⋏ (neg (resA p N e Dh g Dg n ≐ zero) ⋏
    ((degD p N e Dh g Dg n ≐ zero) ⋎ le (succ (degD p N e Dh g Dg n + t)) e))

theorem subst_invAt {m : Nat} (σ : Fin k → PTm m) (p N e Dh g Dg n t : PTm k) :
    (invAt p N e Dh g Dg n t).subst σ =
      invAt (Syn.subst σ p) (Syn.subst σ N) (Syn.subst σ e) (Syn.subst σ Dh) (Syn.subst σ g) (Syn.subst σ Dg)
        (Syn.subst σ n) (Syn.subst σ t) := by
  simp only [invAt, Fm.subst_and, Fm.subst_or, subst_neg, Fm.subst_eq, subst_lt, subst_le, subst_resA, subst_degD,
    PTm.subst_add, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, pw, subst_ap2]

section
variable {p N e Dh g Dg : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
  (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p))
  (hDh : Γ ⊢[PRAAx] lt Dh (pw p e)) (hDg : Γ ⊢[PRAAx] lt Dg (pw p g))
  (hN : Γ ⊢[PRAAx] le (e + succ e + succ g) N)
  (hirrH : Γ ⊢[PRAAx] le (succ zero) (app PacketPolynomial.irred (three p e Dh)))
include hp2 hpc hDh hDg hN hirrH

/-- One step keeps the invariant, with the step counter moving from `t` to `t + 1`. -/
theorem inv_step {n t : PTm k} (hinv : Γ ⊢[PRAAx] invAt p N e Dh g Dg n t) :
    Γ ⊢[PRAAx] invAt p N e Dh g Dg (stepN p N e Dh g Dg n) (succ t) := by
  have hpr := prime_of_test hpc
  have hn : Γ ⊢[PRAAx] lt n (pw p e) := Prf.andE₁ hinv
  have hne : Γ ⊢[PRAAx] neg (resA p N e Dh g Dg n ≐ zero) := Prf.andE₁ (Prf.andE₂ hinv)
  have hdis := Prf.andE₂ (Prf.andE₂ hinv)
  refine .orE (eq_or_ne (degD p N e Dh g Dg n) zero) ?_ ?_
  · -- Degree `0`: the multiplier is kept.
    let Δ : List (Fm PTm k) := (degD p N e Dh g Dg n ≐ zero) :: Γ
    have h0 : Δ ⊢[PRAAx] degD p N e Dh g Dg n ≐ zero := Prf.hyp0
    have hb : Δ ⊢[PRAAx] eqb (degD p N e Dh g Dg n) zero ≐ succ zero := eqb_of_eq h0
    have hst : Δ ⊢[PRAAx] stepN p N e Dh g Dg n ≐ n :=
      (congrAdd (congrMul hb (.eqRefl _)) (congrMul (congrMonus (.eqRefl _) hb) (.eqRefl _))).eqTrans
        ((congrAdd (one_mul _) ((congrMul (monus_self _) (.eqRefl _)).eqTrans (zero_mul _))).eqTrans (add_zero _))
    refine .andI (lt_congr hst.eqSymm (.eqRefl _) hn.wk) (.andI ?_ (.orI₁ ((degD_congr hst).eqTrans h0)))
    exact .impI (.impE hne.wk.wk ((resA_congr hst.wk).eqSymm.eqTrans Prf.hyp0))
  · -- Degree `s ≥ 1`: the next multiplier has a nonzero residue of smaller degree.
    let Δ : List (Fm PTm k) := neg (degD p N e Dh g Dg n ≐ zero) :: Γ
    have hnz : Δ ⊢[PRAAx] neg (degD p N e Dh g Dg n ≐ zero) := Prf.hyp0
    have hs1 := one_le_of_ne hnz
    have hb : Δ ⊢[PRAAx] eqb (degD p N e Dh g Dg n) zero ≐ zero := eqb_of_ne hnz
    have hm1 : Δ ⊢[PRAAx] monus (succ zero) zero ≐ succ zero := Common.monus_of_eq (zero_add _).eqSymm
    have hst : Δ ⊢[PRAAx] stepN p N e Dh g Dg n ≐ nextN p N e Dh g Dg n :=
      (congrAdd (congrMul hb (.eqRefl _)) (congrMul ((congrMonus (.eqRefl _) hb).eqTrans hm1) (.eqRefl _))).eqTrans
        ((congrAdd (zero_mul _) (one_mul _)).eqTrans (zero_add _))
    have hp2Δ : Δ ⊢[PRAAx] le (num 2) p := hp2.wk
    have hpΔ : Δ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2Δ
    have hprΔ : Δ ⊢[PRAAx] Primes.prime p := hpr.wk
    have hDhΔ : Δ ⊢[PRAAx] lt Dh (pw p e) := hDh.wk
    have hDgΔ : Δ ⊢[PRAAx] lt Dg (pw p g) := hDg.wk
    have hNΔ : Δ ⊢[PRAAx] le (e + succ e + succ g) N := hN.wk
    have hnΔ : Δ ⊢[PRAAx] lt n (pw p e) := hn.wk
    have hneΔ : Δ ⊢[PRAAx] neg (resA p N e Dh g Dg n ≐ zero) := hne.wk
    have hirrΔ : Δ ⊢[PRAAx] le (succ zero) (app PacketPolynomial.irred (three p e Dh)) := hirrH.wk
    obtain ⟨_, _, _, _, hse⟩ := step_bounds hp2Δ hprΔ hDhΔ hDgΔ hNΔ hnΔ hneΔ
    have hS := remS_lt hp2Δ hprΔ hDhΔ hDgΔ hNΔ hnΔ hneΔ
    have hSne := next_ne_zero hp2Δ hprΔ hDhΔ hDgΔ hNΔ hnΔ hneΔ hirrΔ hs1
    have hres := res_next hp2Δ hprΔ hDhΔ hDgΔ hNΔ hnΔ hneΔ
    -- The residue of the step is `S`.
    have hres' : Δ ⊢[PRAAx] resA p N e Dh g Dg (stepN p N e Dh g Dg n) ≐ remS p N e Dh g Dg n :=
      (resA_congr hst).eqTrans hres
    have hne' : Δ ⊢[PRAAx] neg (resA p N e Dh g Dg (stepN p N e Dh g Dg n) ≐ zero) :=
      .impI (.impE hSne.wk (hres'.wk.eqSymm.eqTrans Prf.hyp0))
    -- Its degree is below `s`.
    have hlt : Δ ⊢[PRAAx] lt (degD p N e Dh g Dg (stepN p N e Dh g Dg n)) (degD p N e Dh g Dg n) :=
      deg_lt_of_lt hpΔ (lt_congr hres'.eqSymm (.eqRefl _) hS) (le_of_lt hse) hne'
    -- The old bound `s + t + 1 ≤ e` (the case `s = 0` is excluded).
    have hR : Δ ⊢[PRAAx] le (succ (degD p N e Dh g Dg n + t)) e :=
      .orE hdis.wk (.botE _ (.impE hnz.wk Prf.hyp0)) Prf.hyp0
    refine .andI (lt_congr hst.eqSymm (.eqRefl _) (nextN_lt hp2Δ hprΔ hDhΔ hDgΔ hNΔ hnΔ hneΔ))
      (.andI hne' (.orI₂ ?_))
    show Δ ⊢[PRAAx] le (succ (degD p N e Dh g Dg (stepN p N e Dh g Dg n) + succ t)) e
    ipra_le sl hlt + sl hR

/-- The invariant holds after every number `t ≤ e` of steps. -/
theorem invariant (he1 : Γ ⊢[PRAAx] le (succ zero) e)
    (hirrG : Γ ⊢[PRAAx] le (succ zero) (app PacketPolynomial.irred (three p g Dg)))
    (hdist : Γ ⊢[PRAAx] neg ((e ≐ g) ⋏ (Dh ≐ Dg))) :
    Γ ⊢[PRAAx] invAt p N e Dh g Dg (idxAt p N e Dh g Dg e) e := by
  have hpr := prime_of_test hpc
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  let P : Fm PTm (k + 1) :=
    invAt (Syn.shift p) (Syn.shift N) (Syn.shift e) (Syn.shift Dh) (Syn.shift g) (Syn.shift Dg)
      (idxAt (Syn.shift p) (Syn.shift N) (Syn.shift e) (Syn.shift Dh) (Syn.shift g) (Syn.shift Dg) (var 0)) (var 0)
  have hP : P.QF := ⟨lt_QF _ _, ⟨trivial, trivial⟩, trivial, le_QF _ _⟩
  -- At `t = 0` the multiplier is `1`.
  have base : Γ ⊢[PRAAx] P.subst (Syn.inst zero) := by
    simp only [P, subst_invAt, subst_idxAt, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    have hi := idx_zero (Γ := Γ) p N e Dh g Dg
    have hne1 := res_one_ne hp2 hDh hDg hN he1 hirrG hdist
    have h1 : Γ ⊢[PRAAx] lt (succ zero) (pw p e) := lt_of_lt_of_le (hp2 : Γ ⊢[PRAAx] lt (succ zero) p) (le_base_pw he1)
    have hs := (step_bounds hp2 hpr hDh hDg hN h1 hne1).2.2.2.2
    refine .andI (lt_congr hi.eqSymm (.eqRefl _) h1) (.andI ?_ (.orI₂ ?_))
    · exact .impI (.impE hne1.wk ((resA_congr hi.wk).eqSymm.eqTrans Prf.hyp0))
    · exact le_congr (congrSucc ((degD_congr hi).eqSymm.eqTrans (add_zero _).eqSymm)) (.eqRefl _) hs
  -- Each step keeps it.
  have step : P :: Γ.map Fm.shift ⊢[PRAAx] lt (var 0) (Syn.shift e) ⟶ P.subst (Syn.repl (succ (var 0))) := by
    simp only [P, subst_invAt, subst_idxAt, Syn.subst_var, Syn.repl_zero, subst_repl_shift]
    refine .impI ?_
    let Δ : List (Fm PTm (k + 1)) := lt (var 0) (Syn.shift e) :: P :: Γ.map Fm.shift
    have hp2s : Δ ⊢[PRAAx] le (num 2) (Syn.shift p) := (shift_two_le hp2).wk.wk
    have hpcs : Δ ⊢[PRAAx] le (succ zero) (ap1 primeCode (Syn.shift p)) := by
      have h := Order.shift_one_le hpc
      rw [shf_ap1] at h
      exact h.wk.wk
    have hDhs : Δ ⊢[PRAAx] lt (Syn.shift Dh) (pw (Syn.shift p) (Syn.shift e)) := (shift_lt_pw hDh).wk.wk
    have hDgs : Δ ⊢[PRAAx] lt (Syn.shift Dg) (pw (Syn.shift p) (Syn.shift g)) := (shift_lt_pw hDg).wk.wk
    have hNs : Δ ⊢[PRAAx] le (Syn.shift e + succ (Syn.shift e) + succ (Syn.shift g)) (Syn.shift N) := by
      have h := Order.shift_le hN
      simp only [shf_add, shift_succ''] at h
      exact h.wk.wk
    have hirrs : Δ ⊢[PRAAx] le (succ zero)
        (app PacketPolynomial.irred (three (Syn.shift p) (Syn.shift e) (Syn.shift Dh))) := by
      have h := Order.shift_one_le hirrH
      rw [shf_three] at h
      exact h.wk.wk
    have hih : Δ ⊢[PRAAx] P := Prf.hyp1
    have hnext := inv_step hp2s hpcs hDhs hDgs hNs hirrs hih
    have hi := idx_succ (Γ := Δ) (Syn.shift p) (Syn.shift N) (Syn.shift e) (Syn.shift Dh) (Syn.shift g) (Syn.shift Dg)
      (var 0)
    -- Move the invariant from `stepN (idxAt t)` to `idxAt (t + 1)`.
    refine .andI (lt_congr hi.eqSymm (.eqRefl _) (Prf.andE₁ hnext)) (.andI ?_ ?_)
    · exact .impI (.impE (Prf.andE₁ (Prf.andE₂ hnext)).wk ((resA_congr hi.wk).eqSymm.eqTrans Prf.hyp0))
    · refine .orE (Prf.andE₂ (Prf.andE₂ hnext)) ?_ ?_
      · exact .orI₁ ((degD_congr hi.wk).eqTrans Prf.hyp0)
      · exact .orI₂ (le_congr (congrSucc (congrAdd (degD_congr hi.wk).eqSymm (.eqRefl _))) (.eqRefl _) Prf.hyp0)
  have h := qfIndAtMost (P := P) (le_refl e) hP base step
  simp only [P, subst_invAt, subst_idxAt, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at h
  exact h

end

/-! ## The Bézout rows -/

/-- The first row `U`: the scaled multiplier after `e` steps. -/
abbrev bezU (p N e Dh g Dg : PTm k) : PTm k := mulM p N e Dh g Dg (idxAt p N e Dh g Dg e)
/-- The second row `V = −((U · G) quo H)`. -/
abbrev bezV (p N e Dh g Dg : PTm k) : PTm k :=
  pneg p N (qmod p N e Dh (pmul p N (bezU p N e Dh g Dg) (fullWord p g Dg)))

/-- `U · G + V · H = 1` for distinct accepted irreducible labels `H = (e, Dh)`, `G = (g, Dg)` at a
prime `p`, and `U < p^e`. -/
theorem bezout_rows {p N e Dh g Dg : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p)
    (hpc : Γ ⊢[PRAAx] le (succ zero) (ap1 primeCode p))
    (hDh : Γ ⊢[PRAAx] lt Dh (pw p e)) (hDg : Γ ⊢[PRAAx] lt Dg (pw p g))
    (hN : Γ ⊢[PRAAx] le (e + succ e + succ g) N) (he1 : Γ ⊢[PRAAx] le (succ zero) e)
    (hirrH : Γ ⊢[PRAAx] le (succ zero) (app PacketPolynomial.irred (three p e Dh)))
    (hirrG : Γ ⊢[PRAAx] le (succ zero) (app PacketPolynomial.irred (three p g Dg)))
    (hdist : Γ ⊢[PRAAx] neg ((e ≐ g) ⋏ (Dh ≐ Dg))) :
    (Γ ⊢[PRAAx] padd p N (pmul p N (bezU p N e Dh g Dg) (fullWord p g Dg))
        (pmul p N (bezV p N e Dh g Dg) (fullWord p e Dh)) ≐ succ zero) ∧
      (Γ ⊢[PRAAx] lt (bezU p N e Dh g Dg) (pw p e)) := by
  have hpr := prime_of_test hpc
  have hp : Γ ⊢[PRAAx] le (succ zero) p := le_trans le_one_two hp2
  have hinv := invariant hp2 hpc hDh hDg hN hirrH he1 hirrG hdist
  have hn : Γ ⊢[PRAAx] lt (idxAt p N e Dh g Dg e) (pw p e) := Prf.andE₁ hinv
  have hne := Prf.andE₁ (Prf.andE₂ hinv)
  obtain ⟨heN, _, _, _, _⟩ := step_bounds hp2 hpr hDh hDg hN hn hne
  -- After `e` steps the degree is `0`: the bound `s + e + 1 ≤ e` is impossible.
  have hs0 : Γ ⊢[PRAAx] degD p N e Dh g Dg (idxAt p N e Dh g Dg e) ≐ zero := by
    refine .orE (Prf.andE₂ (Prf.andE₂ hinv)) Prf.hyp0 ?_
    exact not_succ_le_self _ _ (le_trans Prf.hyp0 (le_add_left e _))
  have hU1 := res_unit hp2 hpr hDh hDg hN hn hne hs0
  -- `U G = 1 + Q H`, so `U G + (−Q) H = 1`.
  have hUG : Γ ⊢[PRAAx] rmod p N e Dh (pmul p N (bezU p N e Dh g Dg) (fullWord p g Dg)) ≐
      padd p N (pmul p N (bezU p N e Dh g Dg) (fullWord p g Dg))
        (pneg p N (pmul p N (qmod p N e Dh (pmul p N (bezU p N e Dh g Dg) (fullWord p g Dg))) (fullWord p e Dh))) :=
    sub_of_add hp (rmod_ltN hp2 hDh heN _ (pmul_lt _ _ _ _ hp))
      ((padd_comm _ _ hp _ _).eqTrans (msplit hp2 hDh heN _ (pmul_lt _ _ _ _ hp)))
  refine ⟨?_, mulM_lt hp2 hpr hDh hDg hN hn hne⟩
  exact (four_congr addProg (.eqRefl _) (.eqRefl _) (.eqRefl _) (pmul_psmul_left _ _ hp _ _ _)).eqTrans
    (hUG.eqSymm.eqTrans hU1)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
