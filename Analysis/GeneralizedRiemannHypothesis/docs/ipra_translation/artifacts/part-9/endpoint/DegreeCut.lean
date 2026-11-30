import IPRADerivations.Core.CommonLemmas
import PolynomialMasks
import CountBudget
import StockFermat

namespace GRHPort.DegreeCut
open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open GRHPort.Scan GRHPort.PolynomialMasks GRHPort.BoolElim
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
variable {n : Nat} {Γ : List (Fm PTm n)}

abbrev pre (i p k d w : PTm n) := sumPrefix (program _ layer) i (env4 p k d w)
abbrev atRow (t p k d w : PTm n) := app (program _ layer) (push t (env4 p k d w))

/-- With exponent k+1, every degree t+1>k+1 has zero contribution,
even over a nonprime base and for arbitrary target coefficient words. -/
theorem row_cut (t p k d w : PTm n) (h : Γ ⊢[PRAAx] le (succ k) t) :
    Γ ⊢[PRAAx] atRow t p (succ k) d w ≐ zero := by
  let x := push t (env4 p (succ k) d w)
  have e : reads (ctx := ["t","p","k","d","w"]) (Γ := Γ) (v "t"+1) x (succ t) :=
    (exprAdd (PRA.proj 0 _) (numRead 1 _)).eqTrans (succ_eq_add_one _).eqSymm
  have rem : Γ ⊢[PRAAx] GRHPort.Division.R (succ k) (succ t) ≐ succ k :=
    (GRHPort.Division.witness _ _ zero _ (by ipra_ring) ((succ_monus_succ _ _).eqTrans h)).andE₂
  have guard : reads (ctx := ["t","p","k","d","w"]) (Γ := Γ)
      (eqB (modE (v "k") (v "t"+1)) 0) x zero :=
    unequalSZ ((GRHPort.Division.remainderRead (PRA.proj 2 _) e).eqTrans rem) (numRead 0 _)
  exact (exprMul ((exprMul guard e).eqTrans (zero_mul _)) (.eqRefl _)).eqTrans (zero_mul _)

private theorem subPre {m : Nat} (σ : Fin n → PTm m) (i p k d w : PTm n) :
    Syn.subst σ (pre i p k d w) = pre (Syn.subst σ i) (Syn.subst σ p)
      (Syn.subst σ k) (Syn.subst σ d) (Syn.subst σ w) := by
  change app _ _ = app _ _
  congr 1; funext j; fin_cases j <;> rfl

theorem tail_constant (i p k d w : PTm n) : Γ ⊢[PRAAx]
    pre (succ k+i) p (succ k) d w ≐ pre (succ k) p (succ k) d w := by
  let P : Fm PTm (n+1) := pre (Syn.shift (succ k) + var 0) (Syn.shift p)
      (Syn.shift (succ k)) (Syn.shift d) (Syn.shift w) ≐
    pre (Syn.shift (succ k)) (Syn.shift p) (Syn.shift (succ k)) (Syn.shift d) (Syn.shift w)
  have h : Γ ⊢[PRAAx] Fm.all P := by
    refine PRA.qfInd P trivial ?_ ?_
    · simp only [P,Fm.subst_eq,subPre,PTm.subst_add,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact congrAt _ _ (add_zero _)
    · simp only [P,Fm.subst_eq,subPre,PTm.subst_add,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      let K := Syn.shift (succ k)
      let j : PTm (n+1) := var 0
      let C := P::Γ.map Fm.shift
      have hh : C ⊢[PRAAx] le K (K+j) := le_add_right _ _
      have row := row_cut (Γ := C) (K+j) (Syn.shift p) (Syn.shift k) (Syn.shift d) (Syn.shift w) hh
      refine (congrAt _ _ (add_succ K j)).eqTrans ((sumNext _ _ _).eqTrans ?_)
      exact (congrAdd (.eqRefl _) row).eqTrans ((add_zero _).eqTrans Prf.hyp0)
  simpa only [P,Fm.subst_eq,subPre,PTm.subst_add,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
    using h.allE i
where
  congrAt {v : Nat} {Δ : List (Fm PTm v)} (f : PR 5) (u : Env 4 v) {a b : PTm v}
      (h : Δ ⊢[PRAAx] a ≐ b) : Δ ⊢[PRAAx] sumPrefix f a u ≐ sumPrefix f b u :=
    congrApp _ (fun j => Fin.cases h (fun _ => Prf.eqRefl _) j)

theorem factor_truncate (p k d w : PTm n) (bound : Γ ⊢[PRAAx] le (succ k) d) :
    Γ ⊢[PRAAx] app factorSum (env4 p (succ k) d w) ≐ pre (succ k) p (succ k) d w := by
  refine (factorRead _).eqTrans (Prf.eqTrans ?_ (tail_constant (monus d (succ k)) p k d w))
  exact congrApp _ (fun i => Fin.cases (eq_add_of_le bound) (fun _ => Prf.eqRefl _) i)

private theorem allBound {j : Nat} (f : PR (j+1)) (i : PTm n) (u : Env j n) :
    Γ ⊢[PRAAx] le (allPre f i u) one := by
  let a := allPre f i u
  refine .orE (zero_or_succ a) ?_ ?_
  · exact le_congr Prf.hyp0.eqSymm (.eqRefl _) (zero_le _)
  · let Δ := (a ≐ succ (pred a))::Γ
    have c : Δ ⊢[PRAAx] app clipR (fun _ => a) ≐ one :=
      (congrApp _ (fun _ => Prf.hyp0)).eqTrans (clipS _)
    exact le_congr (allIsBit f i u c).eqSymm (.eqRefl _) (le_refl _)

theorem irred_bound (p t a : PTm n) : Γ ⊢[PRAAx] le (app irred (three p (succ t) a)) one := by
  let u := three p (succ t) a
  have outer : reads (Γ := Γ) allDegrees u (allPre (program _ allWords) (monus (succ t) one) u) :=
    ofBound _ _ _ _ (exprSub (PRA.proj 1 _) (numRead 1 _))
  have guard : reads (ctx := irCtx) (Γ := Γ) (leB 1 (v "e")) u one :=
    topLe (numRead 1 _) (PRA.proj 1 _) ((succ_monus_succ _ _).eqTrans (zero_le _))
  have eq := (exprMul guard outer).eqTrans (one_mul _)
  exact le_congr eq.eqSymm (.eqRefl _) (allBound _ _ _)

abbrev innerBody : E ["a","t","p","k","d","w"] :=
  call irred [v "p",v "t"+1,v "a"] * call divides [v "p",v "t"+1,v "a",v "d",v "w"]
abbrev inner (j t p k d w : PTm n) := sumPrefix (program _ innerBody) j (push t (env4 p k d w))

private theorem inner_entry (a t p k d w : PTm n) : Γ ⊢[PRAAx]
    le (terms innerBody (push a (push t (env4 p k d w)))) one := by
  let x := push a (push t (env4 p k d w))
  have et : reads (ctx := ["a","t","p","k","d","w"]) (Γ := Γ) (v "t"+1) x (succ t) :=
    (exprAdd (PRA.proj 1 _) (numRead 1 _)).eqTrans (succ_eq_add_one _).eqSymm
  have ir : reads (ctx := ["a","t","p","k","d","w"]) (Γ := Γ)
      (call irred [v "p",v "t"+1,v "a"]) x (app irred (three p (succ t) a)) := by
    refine (PRA.comp irred _ _).eqTrans (congrApp _ ?_)
    intro j; fin_cases j <;> first | exact et | exact PRA.proj _ _
  have di : reads (ctx := ["a","t","p","k","d","w"]) (Γ := Γ)
      (call divides [v "p",v "t"+1,v "a",v "d",v "w"]) x (app divides (five p (succ t) a d w)) := by
    refine (PRA.comp divides _ _).eqTrans (congrApp _ ?_)
    intro j; fin_cases j <;> first | exact et | exact PRA.proj _ _
  exact le_congr (exprMul ir di).eqSymm (one_mul _)
    (Common.mul_le_mul (irred_bound p t a) (dividesBit _))

private theorem subInner {m : Nat} (σ : Fin n → PTm m) (i t p k d w : PTm n) :
    Syn.subst σ (inner i t p k d w) = inner (Syn.subst σ i) (Syn.subst σ t) (Syn.subst σ p)
      (Syn.subst σ k) (Syn.subst σ d) (Syn.subst σ w) := by
  change app _ _ = app _ _
  congr 1; funext j; fin_cases j <;> rfl

theorem inner_bound (j t p k d w : PTm n) : Γ ⊢[PRAAx] le (inner j t p k d w) j := by
  let P : Fm PTm (n+1) := le (inner (var 0) (Syn.shift t) (Syn.shift p) (Syn.shift k)
    (Syn.shift d) (Syn.shift w)) (var 0)
  have h : Γ ⊢[PRAAx] Fm.all P := by
    refine PRA.qfInd P (le_QF _ _) ?_ ?_
    · simp only [P,subst_le,subInner,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact le_congr (sumZero _ _).eqSymm (.eqRefl _) (le_refl _)
    · simp only [P,subst_le,subInner,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      let C := P::Γ.map Fm.shift
      have ih : C ⊢[PRAAx] P := Prf.hyp0
      have en := inner_entry (Γ := C) (var 0) (Syn.shift t) (Syn.shift p) (Syn.shift k)
        (Syn.shift d) (Syn.shift w)
      exact le_congr (sumNext _ _ _).eqSymm (succ_eq_add_one _).eqSymm (Common.add_le_add ih en)
  simpa only [P,subst_le,subInner,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE j

theorem row_bound (t p k d w : PTm n) : Γ ⊢[PRAAx]
    le (atRow t p k d w) ((succ t)*power p (succ t)) := by
  let x := push t (env4 p k d w)
  let r := GRHPort.Division.R k (succ t)
  let b := eqB (modE (v "k") (v "t"+1)) (0 : E ["t","p","k","d","w"])
  have e : reads (ctx := ["t","p","k","d","w"]) (Γ := Γ) (v "t"+1) x (succ t) :=
    (exprAdd (PRA.proj 0 _) (numRead 1 _)).eqTrans (succ_eq_add_one _).eqSymm
  have re : reads (ctx := ["t","p","k","d","w"]) (Γ := Γ) (modE (v "k") (v "t"+1)) x r :=
    GRHPort.Division.remainderRead (PRA.proj 2 _) e
  have guard : Γ ⊢[PRAAx] le (terms b x) one := by
    refine .orE (zero_or_succ r) ?_ ?_
    · exact le_congr (equalZeros (re.wk.eqTrans Prf.hyp0) (numRead 0 _)).eqSymm (.eqRefl _) (le_refl _)
    · exact le_congr (unequalSZ (re.wk.eqTrans Prf.hyp0) (numRead 0 _)).eqSymm (.eqRefl _) (zero_le _)
  have rd : reads (Γ := Γ) headCount x (inner (power p (succ t)) t p k d w) :=
    sumRead _ _ _ _ _ (call2 powR (PRA.proj 1 _) e)
  have bu := Common.mul_le_mul (Common.mul_le_mul guard (le_refl (succ t)))
    (inner_bound (Γ := Γ) (power p (succ t)) t p k d w)
  exact le_congr (exprMul (exprMul (Prf.eqRefl (terms b x)) e) rd).eqSymm
    (congrMul (one_mul _) (.eqRefl _)) bu

private theorem substPow {m : Nat} (σ : Fin n → PTm m) (x i : PTm n) :
    Syn.subst σ (pw x i) = pw (Syn.subst σ x) (Syn.subst σ i) := subst_ap2 _ _ _ _

private theorem prefix_bound (j s k d w : PTm n) : Γ ⊢[PRAAx]
    le (pre j (succ (succ s)) k d w) (two*j*pw (succ (succ s)) j) := by
  let p := succ (succ s)
  let P : Fm PTm (n+1) := le (pre (var 0) (Syn.shift p) (Syn.shift k) (Syn.shift d) (Syn.shift w))
    (two*(var 0)*pw (Syn.shift p) (var 0))
  have h : Γ ⊢[PRAAx] Fm.all P := by
    refine PRA.qfInd P (le_QF _ _) ?_ ?_
    · simp only [P,subst_le,subPre,substPow,PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero,
        Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact le_congr (sumZero _ _).eqSymm (.eqRefl _) (zero_le _)
    · simp only [P,subst_le,subPre,substPow,PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero,
        Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      let C := P :: Γ.map Fm.shift
      let i : PTm (n+1) := var 0
      let a := Syn.shift p
      have p2 : C ⊢[PRAAx] le two a :=
        (succ_monus_succ _ _).eqTrans ((succ_monus_succ _ _).eqTrans (zero_le _))
      have ih : C ⊢[PRAAx] le (pre i a (Syn.shift k) (Syn.shift d) (Syn.shift w)) (two*i*pw a i) := Prf.hyp0
      have inc := row_bound (Γ := C) i a (Syn.shift k) (Syn.shift d) (Syn.shift w)
      have eq := GRHPort.StockFermat.powersAgree (Γ := C) a (succ i)
      have scale := Common.mul_le_mul (Common.mul_le_mul p2 (le_succ_self i)) (le_refl (pw a i))
      have pay : C ⊢[PRAAx] le (two*i*pw a i) (succ i*pw a (succ i)) := by
        apply le_congr (.eqRefl _) _ scale
        exact (by ipra_ring : C ⊢[PRAAx] a*succ i*pw a i ≐ succ i*(pw a i*a)).eqTrans
          (congrMul (.eqRefl _) (pw_succ _ _).eqSymm)
      have total := Common.add_le_add (le_trans ih pay)
        (le_congr (.eqRefl _) (congrMul (.eqRefl _) eq) inc)
      exact le_congr (sumNext _ _ _).eqSymm (by ipra_ring) total
  simpa only [P,subst_le,subPre,substPow,PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero,
    Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE j

theorem factor_envelope (s k d w : PTm n) : Γ ⊢[PRAAx]
    le (app factorSum (env4 (succ (succ s)) (succ k) d w))
       (two*(succ k)*pw (succ (succ s)) (succ k)) := by
  let p := succ (succ s)
  refine .orE (le_total d (succ k)) ?_ ?_
  · let C := le d (succ k)::Γ
    have hd : C ⊢[PRAAx] le d (succ k) := Prf.hyp0
    have cmp := Common.mul_le_mul (mul_le_mul_left two hd)
      (pw_le_pw_exp (a := p) ((succ_monus_succ _ _).eqTrans (zero_le _)) hd)
    exact le_congr (factorRead _).eqSymm (.eqRefl _) (le_trans (prefix_bound d s (succ k) d w) cmp)
  · exact le_congr (factor_truncate _ _ _ _ Prf.hyp0).eqSymm (.eqRefl _) (prefix_bound _ s _ _ _)

theorem literal_envelope (d H u b s k : PTm n) : Γ ⊢[PRAAx]
    le (app rootDegree (six d H u b (succ (succ s)) (succ k))) (two*(succ k)*pw (succ (succ s)) (succ k)) := by
  let p := succ (succ s)
  let env := six d H u b p (succ k)
  let w := residue d H u b p
  have rd : reads (ctx := ["d","H","u","v","p","k"]) (Γ := Γ)
      (call residueWord [v "d",v "H",v "u",v "v",v "p"]) env w := by
    refine (PRA.comp residueWord _ _).eqTrans (congrApp _ ?_)
    intro j; fin_cases j <;> exact PRA.proj _ _
  have eq : Γ ⊢[PRAAx] app rootDegree env ≐ app factorSum (env4 p (succ k) d w) := by
    apply iteS (u := zero)
    · exact topLe (numRead 2 _) (PRA.proj 4 _) ((succ_monus_succ _ _).eqTrans ((succ_monus_succ _ _).eqTrans (zero_le _)))
    apply iteZ (unequalSZ (PRA.proj 5 _) (numRead 0 _))
    refine (PRA.comp factorSum _ _).eqTrans (congrApp _ ?_)
    intro j; fin_cases j <;> first | exact rd | exact PRA.proj _ _
  exact le_congr eq.eqSymm (.eqRefl _) (factor_envelope _ _ _ _)

abbrev literal_formula : Fm PTm 6 :=
  let d : PTm 6 := var 0
  let H : PTm 6 := var 1
  let u : PTm 6 := var 2
  let b : PTm 6 := var 3
  let p : PTm 6 := succ (succ (var 4))
  let K : PTm 6 := succ (var 5)
  le (app rootDegree (six d H u b p K)) (two*K*pw p K)

theorem literal_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6 literal_formula :=
  closeUniv 6 (literal_envelope (var 0) (var 1) (var 2) (var 3) (var 4) (var 5))

#print axioms literal_closed
#print axioms factor_envelope
#print axioms literal_envelope

#print axioms irred_bound
#print axioms inner_bound
#print axioms row_bound

#print axioms row_cut
#print axioms tail_constant
#print axioms factor_truncate
end GRHPort.DegreeCut
