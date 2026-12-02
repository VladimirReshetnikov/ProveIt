import IPRADerivations.AnalyticNumberTheory.GRH.ScanTransfer

/-!
# GRH in iPRA, step 40: the residual scan

Step (d) of the plan for `factorWordBound` follows the scan of `factorSum(p, k, d, w)`: the labels
`(e, a) = (t + 1, a)` are visited for `t < d` and, inside, for `a < p^{t+1}`. The scan carries a
state `S = ⟨⟨r, D⟩, c⟩`: a monic residual `(r, D)` (degree `r`, lower word `D`) and the charged
degree `c`. At the label `(e, a)` the charge bit is

    χ = irred(p, e, a) · divides(p, e, a, r, D),

and the step divides the label out of the residual when `χ = 1`:

    ⟨⟨r ∸ χ e, χ · Q + (1 ∸ χ) · D⟩, c + χ e⟩,     Q the packet's quotient word.

The charge asks for divisibility of the *current* residual, so the accounting needs no global
fact: `r + c` is constant and `D < p^r` (`acc_step`). Whether every accepted label of the input is
charged is the separate survival argument of the next module.

The scan is two primitive recursions, `inAt` over `a` (one degree) and `outAt` over `t`, with
their recursion equations (`in_zero`, `in_succ`, `out_zero`, `out_succ`). The packet's `irred` and
`divides` are bits (`irred_le_one`, `divides_le_one`).
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open LeanProofs.ConciseIPRA
open LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage
open scoped Fm
open scoped LeanProofs.IPRA.Atoms
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (monus num pred)
open LeanProofs.ConciseIPRA.Syn (var)

variable {k : Nat} {Γ : List (Fm PTm k)}

/-! ## Bits -/

theorem leBit_le_one (x y : PTm k) : Γ ⊢[PRAAx] le (leBit x y) (succ zero) :=
  Common.monus_le_self _ _

theorem some_le_one {name : String} {ctx : List String} (body : E (name :: ctx))
    (w : Fin ctx.length → PTm k) (J : PTm k) :
    Γ ⊢[PRAAx] le (aggAt .someBit body J w) (succ zero) := by
  refine .orE (zero_or_succ J) ?_ ?_
  · have hJ : ((J ≐ zero) :: Γ) ⊢[PRAAx] J ≐ zero := Prf.hyp0
    refine le_congr ?_ (.eqRefl _) (zero_le (succ zero))
    refine (agg_zero_someBit body w).eqSymm.eqTrans (congrApp _ (fun i => ?_))
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hJ.eqSymm
    · exact .eqRefl _
  · have hJ : ((J ≐ succ (pred J)) :: Γ) ⊢[PRAAx] J ≐ succ (pred J) := Prf.hyp0
    refine le_congr ?_ (.eqRefl _)
      (Common.sg_le_one (aggAt .someBit body (pred J) w + bodyAt body (pred J) w))
    refine (agg_any_succ body (pred J) w).eqSymm.eqTrans (congrApp _ (fun i => ?_))
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hJ.eqSymm
    · exact .eqRefl _

theorem irred_le_one (p e a : PTm k) :
    Γ ⊢[PRAAx] le (app PacketPolynomial.irred (three p e a)) (succ zero) :=
  le_congr (readIrred _).eqSymm (one_mul _)
    (Common.mul_le_mul (leBit_le_one _ _) (every_le_one _ _ _))

theorem divides_le_one (p e a d w : PTm k) :
    Γ ⊢[PRAAx] le (app PacketPolynomial.divides (five p e a d w)) (succ zero) :=
  le_congr (readDivides _).eqSymm (one_mul _)
    (Common.mul_le_mul (leBit_le_one _ _) (some_le_one _ _ _))

/-- The test that a label is irreducible and divides the word. -/
abbrev labelBit (p e a d w : PTm k) : PTm k :=
  app PacketPolynomial.irred (three p e a) * app PacketPolynomial.divides (five p e a d w)

theorem labelBit_le_one (p e a d w : PTm k) : Γ ⊢[PRAAx] le (labelBit p e a d w) (succ zero) :=
  le_congr (.eqRefl _) (one_mul _) (Common.mul_le_mul (irred_le_one _ _ _) (divides_le_one _ _ _ _ _))

/-- A product of two bits that is at least `1` makes the second factor `1`. -/
theorem right_eq_one {x y : PTm k} (hy : Γ ⊢[PRAAx] le y (succ zero))
    (h : Γ ⊢[PRAAx] le (succ zero) (x * y)) : Γ ⊢[PRAAx] y ≐ succ zero :=
  le_antisymm hy (one_le_right h)

theorem labelBit_accepts {p e a d w : PTm k} (h : Γ ⊢[PRAAx] labelBit p e a d w ≐ succ zero) :
    Γ ⊢[PRAAx] le (succ zero) (app PacketPolynomial.irred (three p e a)) ⋏
      (app PacketPolynomial.divides (five p e a d w) ≐ succ zero) :=
  .andI (one_le_left (one_le_of_eq_one h)) (right_eq_one (divides_le_one _ _ _ _ _) (one_le_of_eq_one h))

/-- A bit is `0` or `1`. -/
theorem bit_cases {x : PTm k} (h : Γ ⊢[PRAAx] le x (succ zero)) :
    Γ ⊢[PRAAx] (x ≐ zero) ⋎ (x ≐ succ zero) := by
  refine .orE (lt_or_eq_of_le h) ?_ (.orI₂ Prf.hyp0)
  refine .orI₁ ?_
  exact le_antisymm (Order.le_of_lt_succ Prf.hyp0) (zero_le _)

/-! ## The state -/

abbrev mkS (r D c : PTm k) : PTm k := pairT (pairT r D) c
abbrev rOf (S : PTm k) : PTm k := fstT (fstT S)
abbrev dOf (S : PTm k) : PTm k := sndT (fstT S)
abbrev cOf (S : PTm k) : PTm k := sndT S

theorem r_mk (r D c : PTm k) : Γ ⊢[PRAAx] rOf (mkS r D c) ≐ r :=
  (congrFstT (fst_pair _ _)).eqTrans (fst_pair _ _)
theorem d_mk (r D c : PTm k) : Γ ⊢[PRAAx] dOf (mkS r D c) ≐ D :=
  (congrSndT (fst_pair _ _)).eqTrans (snd_pair _ _)
theorem c_mk (r D c : PTm k) : Γ ⊢[PRAAx] cOf (mkS r D c) ≐ c := snd_pair _ _

/-- The charge bit of the label `(e, a)` on the state `S`. -/
abbrev chg (p e a S : PTm k) : PTm k :=
  labelBit p e a (rOf S) (dOf S)

/-- The packet's quotient of the residual by the label. -/
abbrev qS (p e a S : PTm k) : PTm k := quotWord (five p e a (rOf S) (dOf S))

/-- One step of the scan at the label `(e, a)`. -/
abbrev stepS (p e a S : PTm k) : PTm k :=
  mkS (monus (rOf S) (chg p e a S * e))
    (chg p e a S * qS p e a S + monus (succ zero) (chg p e a S) * dOf S)
    (cOf S + chg p e a S * e)

theorem chg_le_one (p e a S : PTm k) : Γ ⊢[PRAAx] le (chg p e a S) (succ zero) :=
  labelBit_le_one _ _ _ _ _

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

/-! ## Substitution -/

theorem subst_app3 {m : Nat} (σ : Fin k → PTm m) (f : PR 3) (a b c : PTm k) :
    Syn.subst σ (app f (three a b c)) = app f (three (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ c)) := by
  rw [ConciseIPRA.PTm.subst_app]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem subst_app5 {m : Nat} (σ : Fin k → PTm m) (f : PR 5) (a b c d e : PTm k) :
    Syn.subst σ (app f (five a b c d e)) =
      app f (five (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ c) (Syn.subst σ d) (Syn.subst σ e)) := by
  rw [ConciseIPRA.PTm.subst_app]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem subst_five_fun {m : Nat} (σ : Fin k → PTm m) (a b c d e : PTm k) :
    (fun i => Syn.subst σ (five a b c d e i)) =
      five (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ c) (Syn.subst σ d) (Syn.subst σ e) := by
  funext i
  fin_cases i <;> rfl

theorem subst_quotWord {m : Nat} (σ : Fin k → PTm m) (p e a d w : PTm k) :
    Syn.subst σ (quotWord (five p e a d w)) =
      quotWord (five (Syn.subst σ p) (Syn.subst σ e) (Syn.subst σ a) (Syn.subst σ d) (Syn.subst σ w)) := by
  show Syn.subst σ (aggAt .maximum (witBody divBody) (pw p (monus d e)) (five p e a d w)) =
    aggAt .maximum (witBody divBody) (pw (Syn.subst σ p) (monus (Syn.subst σ d) (Syn.subst σ e)))
      (five (Syn.subst σ p) (Syn.subst σ e) (Syn.subst σ a) (Syn.subst σ d) (Syn.subst σ w))
  simp only [aggAt]
  rw [ConciseIPRA.PTm.subst_app]
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · show Syn.subst σ (pw p (monus d e)) = pw (Syn.subst σ p) (monus (Syn.subst σ d) (Syn.subst σ e))
    simp only [pw, subst_ap2, PTm.subst_monus]
  · exact congrFun (subst_five_fun σ p e a d w) i

theorem subst_stepS {m : Nat} (σ : Fin k → PTm m) (p e a S : PTm k) :
    Syn.subst σ (stepS p e a S) =
      stepS (Syn.subst σ p) (Syn.subst σ e) (Syn.subst σ a) (Syn.subst σ S) := by
  simp only [stepS, mkS, chg, labelBit, qS, rOf, dOf, cOf, subst_pairT, subst_fstT, subst_sndT, PTm.subst_add,
    PTm.subst_mul, PTm.subst_monus, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, subst_app3,
    subst_app5, subst_quotWord]

/-! ## The scan over one degree -/

/-- Variables: `0 = a`, `1 = S`, then `p, e, S₀`. -/
abbrev inStep : PTm 5 := stepS (var 2) (var 3) (var 0) (var 1)

def inF : PR 4 := recDef (var 2) inStep

/-- The state after the labels `(e, 0), …, (e, a − 1)`, from `S₀`. -/
abbrev inAt (p e S₀ a : PTm k) : PTm k := app inF (Fin.cases a (three p e S₀))

theorem subst_inAt {m : Nat} (σ : Fin k → PTm m) (p e S₀ a : PTm k) :
    Syn.subst σ (inAt p e S₀ a) = inAt (Syn.subst σ p) (Syn.subst σ e) (Syn.subst σ S₀) (Syn.subst σ a) := by
  show Syn.subst σ (app inF _) = app inF _
  rw [ConciseIPRA.PTm.subst_app]
  congr 1
  funext i
  refine Fin.cases rfl (fun i => ?_) i
  fin_cases i <;> rfl

theorem in_zero (p e S₀ : PTm k) : Γ ⊢[PRAAx] inAt p e S₀ zero ≐ S₀ :=
  rec_zero (var 2) inStep (three p e S₀)

theorem in_succ (p e S₀ a : PTm k) :
    Γ ⊢[PRAAx] inAt p e S₀ (succ a) ≐ stepS p e a (inAt p e S₀ a) := by
  have h := rec_succ (Γ := Γ) (var 2 : PTm 3) inStep a (three p e S₀)
  simp only [inStep, subst_stepS, Syn.subst_var] at h
  exact h

/-! ## The whole scan -/

/-- Variables: `0 = p`, `1 = d`, `2 = w`. -/
abbrev outBase : PTm 3 := mkS (var 1) (var 2) zero

/-- Variables: `0 = t`, `1 = S`, then `p, d, w`. -/
abbrev outStep : PTm 5 := inAt (var 2) (succ (var 0)) (var 1) (pw (var 2) (succ (var 0)))

def outF : PR 4 := recDef outBase outStep

/-- The state after the degrees `1, …, t`, from the input `(d, w)` with charge `0`. -/
abbrev outAt (p d w t : PTm k) : PTm k := app outF (Fin.cases t (three p d w))

theorem subst_outAt {m : Nat} (σ : Fin k → PTm m) (p d w t : PTm k) :
    Syn.subst σ (outAt p d w t) = outAt (Syn.subst σ p) (Syn.subst σ d) (Syn.subst σ w) (Syn.subst σ t) := by
  show Syn.subst σ (app outF _) = app outF _
  rw [ConciseIPRA.PTm.subst_app]
  congr 1
  funext i
  refine Fin.cases rfl (fun i => ?_) i
  fin_cases i <;> rfl

theorem out_zero (p d w : PTm k) : Γ ⊢[PRAAx] outAt p d w zero ≐ mkS d w zero := by
  have h := rec_zero (Γ := Γ) outBase outStep (three p d w)
  simp only [outBase, mkS, subst_pairT, Syn.subst_var, ConciseIPRA.PTm.subst_zero] at h
  exact h

theorem out_succ (p d w t : PTm k) :
    Γ ⊢[PRAAx] outAt p d w (succ t) ≐ inAt p (succ t) (outAt p d w t) (pw p (succ t)) := by
  have h := rec_succ (Γ := Γ) outBase outStep t (three p d w)
  simp only [outStep, subst_inAt, pw, subst_ap2, ConciseIPRA.PTm.subst_succ, Syn.subst_var] at h
  exact h

/-! ## Accounting -/

/-- The scan invariant: `r + c = d₀` and `D < p^r`. -/
abbrev accInv (p d₀ S : PTm k) : Fm PTm k := (rOf S + cOf S ≐ d₀) ⋏ lt (dOf S) (pw p (rOf S))

theorem subst_accInv {m : Nat} (σ : Fin k → PTm m) (p d₀ S : PTm k) :
    (accInv p d₀ S).subst σ = accInv (Syn.subst σ p) (Syn.subst σ d₀) (Syn.subst σ S) := by
  simp only [accInv, rOf, dOf, cOf, Fm.subst_and, Fm.subst_eq, subst_lt, PTm.subst_add, subst_fstT, subst_sndT,
    pw, subst_ap2]

theorem acc_congr {p d₀ S S' : PTm k} (h : Γ ⊢[PRAAx] S ≐ S') (hi : Γ ⊢[PRAAx] accInv p d₀ S) :
    Γ ⊢[PRAAx] accInv p d₀ S' := by
  let P := accInv (Syn.shift p) (Syn.shift d₀) (var 0)
  have hS : Γ ⊢[PRAAx] P.subst (Syn.inst S) := by
    simpa only [P, subst_accInv, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using hi
  simpa only [P, subst_accInv, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using Prf.eqSubst1 P h hS

/-- The input word with zero charge has the accounting invariant. -/
theorem acc_start {p d w : PTm k} (hw : Γ ⊢[PRAAx] lt w (pw p d)) :
    Γ ⊢[PRAAx] accInv p d (mkS d w zero) :=
  .andI ((congrAdd (r_mk _ _ _) (c_mk _ _ _)).eqTrans (add_zero _))
    (lt_congr (d_mk _ _ _).eqSymm (congrAp2 powF (r_mk _ _ _).eqSymm (.eqRefl p)) hw)

/-- One step keeps the invariant, never lowers the charge, and charges `e` exactly when `χ = 1`. -/
theorem acc_step {p e a S d₀ : PTm k} (hp2 : Γ ⊢[PRAAx] le (num 2) p) (ha : Γ ⊢[PRAAx] lt a (pw p e))
    (hinv : Γ ⊢[PRAAx] accInv p d₀ S) :
    Γ ⊢[PRAAx] accInv p d₀ (stepS p e a S) ⋏
      (cOf (stepS p e a S) ≐ cOf S + chg p e a S * e) := by
  have hrc : Γ ⊢[PRAAx] rOf S + cOf S ≐ d₀ := Prf.andE₁ hinv
  have hD : Γ ⊢[PRAAx] lt (dOf S) (pw p (rOf S)) := Prf.andE₂ hinv
  have hc' : Γ ⊢[PRAAx] cOf (stepS p e a S) ≐ cOf S + chg p e a S * e := c_mk _ _ _
  refine .andI ?_ hc'
  refine .orE (bit_cases (chg_le_one p e a S)) ?_ ?_
  · -- `χ = 0`: the residual is unchanged.
    let Δ : List (Fm PTm k) := (chg p e a S ≐ zero) :: Γ
    have h0 : Δ ⊢[PRAAx] chg p e a S ≐ zero := Prf.hyp0
    have hχe : Δ ⊢[PRAAx] chg p e a S * e ≐ zero := (congrMul h0 (.eqRefl _)).eqTrans (zero_mul _)
    have hs := step_zero h0
    have hr := Prf.andE₁ hs
    have hd := Prf.andE₂ hs
    have hc : Δ ⊢[PRAAx] cOf (stepS p e a S) ≐ cOf S :=
      hc'.wk.eqTrans ((congrAdd (.eqRefl _) hχe).eqTrans (add_zero _))
    refine .andI ((congrAdd hr hc).eqTrans hrc.wk) ?_
    exact lt_congr hd.eqSymm (congrAp2 powF hr.eqSymm (.eqRefl p)) hD.wk
  · -- `χ = 1`: the label divides the residual, and the step divides it out.
    let Δ : List (Fm PTm k) := (chg p e a S ≐ succ zero) :: Γ
    have h1 : Δ ⊢[PRAAx] chg p e a S ≐ succ zero := Prf.hyp0
    have w := word_of_divides hp2.wk ha.wk hD.wk (Prf.andE₂ (labelBit_accepts h1))
    have her : Δ ⊢[PRAAx] le e (rOf S) := Prf.andE₁ w
    have hq : Δ ⊢[PRAAx] lt (qS p e a S) (pw p (monus (rOf S) e)) := Prf.andE₁ (Prf.andE₂ w)
    have hχe : Δ ⊢[PRAAx] chg p e a S * e ≐ e := (congrMul h1 (.eqRefl _)).eqTrans (one_mul _)
    have hs := step_one h1
    have hr := Prf.andE₁ hs
    have hd := Prf.andE₂ hs
    have hc : Δ ⊢[PRAAx] cOf (stepS p e a S) ≐ cOf S + e :=
      hc'.wk.eqTrans (congrAdd (.eqRefl _) hχe)
    have e₂ := eq_add_of_le her
    refine .andI ?_ ?_
    · refine (congrAdd hr hc).eqTrans ?_
      refine withEq e₂ fun f₂ => withEq hrc.wk fun f₃ => ?_
      apply deriveNat; ipra_simps; linear_combination f₃ - f₂
    · exact lt_congr hd.eqSymm (congrAp2 powF hr.eqSymm (.eqRefl p)) hq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
