import LinearDivisors
namespace GRHPort.Scan
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)
open scoped Fm
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
variable {n : Nat} {Γ : List (Fm PTm n)}
abbrev prefQ (j a b : PTm n) := mxPrefix coeff j (pair a b)
abbrev qrow (j a b : PTm n) := app coeff (push j (pair a b))
private theorem zeroRow (a b : PTm n) : Prf PRAAx Γ (qrow zero a b ≐ zero) :=
  (exprMul (PRA.proj 0 _) (.eqRefl _)).eqTrans (zero_mul _)
private theorem succRowPrev (j b : PTm n) : Prf PRAAx Γ (qrow (succ j) b (succ b) ≐ zero) := by
  have eq : Prf PRAAx Γ (succ j * succ b ≐ succ (j * succ b) + b) :=
    (succ_mul _ _).eqTrans ((add_succ _ _).eqTrans (succ_add _ _).eqSymm)
  have ne := (congrMonus eq (Prf.eqRefl b)).eqTrans (add_monus _ _)
  have bit : reads (ctx := ["i","a","b"]) (Γ := Γ)
      (leB (v "i"*v "b") (v "a")) (push (succ j) (pair b (succ b))) zero :=
    failLe (exprMul (PRA.proj 0 _) (PRA.proj 2 _)) (PRA.proj 1 _) ne
  exact (exprMul (PRA.proj 0 _) bit).eqTrans (mul_zero _)
private theorem succRowSelf (j b : PTm n) : Prf PRAAx Γ (qrow (succ (succ j)) (succ b) (succ b) ≐ zero) := by
  have ne := (congrMonus (succ_mul (Γ := Γ) (succ j) (succ b)) (Prf.eqRefl (succ b))).eqTrans <|
    (add_monus _ _).eqTrans ((succ_mul _ _).eqTrans (add_succ _ _))
  have bit : reads (ctx := ["i","a","b"]) (Γ := Γ)
      (leB (v "i"*v "b") (v "a")) (push (succ (succ j)) (pair (succ b) (succ b))) zero :=
    failLe (exprMul (PRA.proj 0 _) (PRA.proj 2 _)) (PRA.proj 1 _) ne
  exact (exprMul (PRA.proj 0 _) bit).eqTrans (mul_zero _)
private theorem oneRow (a : PTm n) : Prf PRAAx Γ (qrow (num 1) a a ≐ num 1) := by
  have bit : reads (ctx := ["i","a","b"]) (Γ := Γ)
      (leB (v "i"*v "b") (v "a")) (push (num 1) (pair a a)) (num 1) :=
    topLe ((exprMul (PRA.proj 0 _) (PRA.proj 2 _)).eqTrans (one_mul _)) (PRA.proj 1 _) (monus_self _)
  exact (exprMul (PRA.proj 0 _) bit).eqTrans (one_mul _)
private theorem mxEqualZero (v : PTm n) : Prf PRAAx Γ (app maxR (pair v zero) ≐ v) := by
  refine (PRA.comp addR _ _).eqTrans <| (addRead _).eqTrans <| Prf.eqTrans ?_ (add_zero _)
  apply congrAdd (PRA.proj 0 _)
  refine (PRA.comp subR _ _).eqTrans <| (subRead _).eqTrans ?_
  exact (congrMonus (PRA.proj 1 _) (PRA.proj 0 _)).eqTrans (zero_monus _)
private theorem zeroStays (j a b : PTm n) (h : Prf PRAAx Γ (qrow j a b ≐ zero)) :
    Prf PRAAx Γ (prefQ (succ j) a b ≐ prefQ j a b) := by
  refine (mxNext _ _ _).eqTrans <| Prf.eqTrans (congrApp maxR (us := pair (prefQ j a b) zero) ?_) (mxEqualZero _)
  intro k; rcases (show k=0 ∨ k=1 by omega) with hk|hk <;> subst k <;> first | exact .eqRefl _ | exact h
private theorem subPref {k : Nat} (σ : Env n k) (j a b : PTm n) :
    Syn.subst σ (prefQ j a b) = prefQ (Syn.subst σ j) (Syn.subst σ a) (Syn.subst σ b) := by
  change app _ _ = app _ _
  congr 1; funext t; rcases ((by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) t) with h|h|h <;> subst t <;> rfl
private abbrev prevI : Fm PTm 2 :=
  prefQ (succ (Syn.var 0)) (Syn.var 1) (succ (Syn.var 1)) ≐ zero
private abbrev sameI : Fm PTm 2 :=
  prefQ (succ (succ (Syn.var 0))) (succ (Syn.var 1)) (succ (Syn.var 1)) ≐ num 1
private theorem prevAll : Prf PRAAx [] prevI := by
  apply LeanProofs.IPRA.ind prevI trivial
  · simp only [prevI, Fm.subst_eq, subPref, PTm.subst_succ, Syn.subst_var, Syn.inst_zero, Syn.inst_one, PTm.subst_zero]
    exact maxPush (mxZ _ _) (zeroRow _ _)
  · simp only [prevI, Fm.subst_eq, subPref, PTm.subst_succ, Syn.subst_var, Syn.repl_zero, repl_one, PTm.subst_zero]
    exact (zeroStays _ _ _ (succRowPrev _ _)).eqTrans Prf.hyp0
private theorem sameAll : Prf PRAAx [] sameI := by
  apply LeanProofs.IPRA.ind sameI trivial
  · simp only [sameI, Fm.subst_eq, subPref, PTm.subst_succ, Syn.subst_var, Syn.inst_zero, Syn.inst_one, PTm.subst_num]
    exact maxPush (maxPush (mxZ _ _) (zeroRow _ _)) (oneRow _)
  · simp only [sameI, Fm.subst_eq, subPref, PTm.subst_succ, Syn.subst_var, Syn.repl_zero, repl_one, PTm.subst_num]
    exact (zeroStays _ _ _ (succRowSelf _ _)).eqTrans Prf.hyp0
private theorem quotientPrefix (a b : PTm n) :
    Prf PRAAx Γ (app quotientR (pair a (succ b)) ≐ prefQ (succ a) a (succ b)) := by
  apply iteS (PRA.proj 1 _)
  apply ofBound
  exact (exprAdd (PRA.proj 0 _) (numRead 1 _)).eqTrans (succ_eq_add_one _).eqSymm
theorem qPrev (b : PTm n) : Prf PRAAx Γ (app quotientR (pair b (succ b)) ≐ zero) := by
  have h := LeanProofs.IPRA.inst (Γ := Γ) prevAll (pair b b)
  simp only [prevI, Fm.subst_eq, subPref, PTm.subst_succ, Syn.subst_var, PTm.subst_zero] at h
  exact (quotientPrefix _ _).eqTrans h
theorem qSelf (b : PTm n) : Prf PRAAx Γ (app quotientR (pair (succ b) (succ b)) ≐ num 1) := by
  have h := LeanProofs.IPRA.inst (Γ := Γ) sameAll (pair b b)
  simp only [sameI, Fm.subst_eq, subPref, PTm.subst_succ, Syn.subst_var, PTm.subst_num] at h
  exact (quotientPrefix _ _).eqTrans h
theorem qZero (b : PTm n) : Prf PRAAx Γ (app quotientR (pair zero b) ≐ zero) := by
  refine .orE (zero_or_succ b) ?_ ?_
  · exact iteZ ((PRA.proj 1 _).eqTrans Prf.hyp0) (numRead 0 _)
  · have h : Prf PRAAx ((b ≐ succ (pred b))::Γ)
        (app quotientR (pair zero b) ≐ app quotientR (pair zero (succ (pred b)))) := by
      apply congrApp; intro j; rcases ((by decide : ∀ j : Fin 2, j=0 ∨ j=1) j) with e|e <;> subst j <;> first | exact .eqRefl _ | exact Prf.hyp0
    exact h.eqTrans ((quotientPrefix _ _).eqTrans (maxPush (mxZ _ _) (zeroRow _ _)))

end GRHPort.Scan
