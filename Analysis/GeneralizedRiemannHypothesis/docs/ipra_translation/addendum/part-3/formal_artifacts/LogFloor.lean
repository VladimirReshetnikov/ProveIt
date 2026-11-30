import ResidueWord
namespace GRHPort.LogFloor
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)
open GRHPort.Scan
open scoped Fm
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
variable {n : Nat} {Γ : List (Fm PTm n)}

abbrev P (j : PTm n) := power (num 2) j
abbrev L (x : PTm n) := app logCode (fun _ => x)
private abbrev row : E ["i","x"] := v "i" * leB (powE 2 (v "i")) (v "x")
private abbrev pref (j x : PTm n) := mxPrefix (program _ row) j (fun _ => x)
private theorem readLog (x : PTm n) : Prf PRAAx Γ (L x ≐ pref (succ x) x) :=
  ofBound _ _ _ _ ((exprAdd (PRA.proj 0 _) (numRead 1 _)).eqTrans (succ_eq_add_one _).eqSymm)
private theorem powCong {a b : PTm n} (h : Prf PRAAx Γ (a ≐ b)) : Prf PRAAx Γ (P a ≐ P b) := by
  apply congrApp; intro j; rcases (show j=0 ∨ j=1 by omega) with e|e <;> subst j <;> first | exact h | exact .eqRefl _
private theorem powStep (j : PTm n) : Prf PRAAx Γ (P (succ j) ≐ P j + P j) := by
  let g : PR 3 := binary mulR (.proj 1) (.proj 2)
  let f : PR 2 := .prec (numeral 1) g
  have front (u : PTm n) : Prf PRAAx Γ (P u ≐ app f (pair u (num 2))) := by
    refine (PRA.comp f _ _).eqTrans (congrApp f ?_)
    intro i; rcases (show i=0 ∨ i=1 by omega) with e|e <;> subst i <;> exact PRA.proj _ _
  refine (front _).eqTrans <| (PRA.precSucc _ _ j (fun _ => num 2)).eqTrans <|
    (PRA.comp mulR _ _).eqTrans <| (mulRead _).eqTrans <| Prf.eqTrans
      (congrMul ((PRA.proj 1 _).eqTrans (front _).eqSymm) (PRA.proj 2 _)) ?_
  exact (mul_succ _ _).eqTrans (congrAdd ((mul_comm _ _).eqTrans (one_mul _)) (.eqRefl _))
private theorem sle {a b : PTm n} (h : Prf PRAAx Γ (le a b)) : Prf PRAAx Γ (le (succ a) (succ b)) :=
  (succ_monus_succ a b).eqTrans h
private theorem posDiff {a b : PTm n} (h : Prf PRAAx Γ (monus a b ≐ succ (pred (monus a b)))) :
    Prf PRAAx Γ (le (succ b) a) := by
  refine .orE (le_total a b) ?_ ?_
  · exact succ_ne_zero' _ (h.wk.eqSymm.eqTrans Prf.hyp0)
  · have eq := (eq_add_of_le (show Prf PRAAx (le b a :: Γ) (le b a) from Prf.hyp0)).eqTrans (congrAdd (.eqRefl _) h.wk)
    exact le_of_eq_add (eq.eqTrans ((add_succ _ _).eqTrans (succ_add _ _).eqSymm))
private theorem maxEq {a b : PTm n} (h : Prf PRAAx Γ (le a b)) :
    Prf PRAAx Γ (app maxR (pair a b) ≐ b) := by
  refine (PRA.comp addR _ _).eqTrans <| (addRead _).eqTrans <| Prf.eqTrans ?_ (eq_add_of_le h).eqSymm
  exact congrAdd (PRA.proj 0 _) ((PRA.comp subR _ _).eqTrans ((subRead _).eqTrans (congrMonus (PRA.proj 1 _) (PRA.proj 0 _))))
private theorem maxZero (a : PTm n) : Prf PRAAx Γ (app maxR (pair a zero) ≐ a) := by
  refine (PRA.comp addR _ _).eqTrans <| (addRead _).eqTrans <| Prf.eqTrans ?_ (add_zero _)
  exact congrAdd (PRA.proj 0 _) ((PRA.comp subR _ _).eqTrans ((subRead _).eqTrans ((congrMonus (PRA.proj 1 _) (PRA.proj 0 _)).eqTrans (zero_monus _))))
private theorem maxCong {a b c d : PTm n} (h : Prf PRAAx Γ (a ≐ c)) (g : Prf PRAAx Γ (b ≐ d)) :
    Prf PRAAx Γ (app maxR (pair a b) ≐ app maxR (pair c d)) := by
  apply congrApp; intro j; rcases (show j=0 ∨ j=1 by omega) with e|e <;> subst j <;> assumption
private theorem accept (i x : PTm n) (h : Prf PRAAx Γ (le (P i) x))
    (b : Prf PRAAx Γ (le (pref i x) i)) : Prf PRAAx Γ (pref (succ i) x ≐ i) := by
  have bit : reads (ctx := ["i","x"]) (Γ := Γ) (leB (powE 2 (v "i")) (v "x")) (push i (fun _ => x)) (num 1) :=
    topLe (call2 powR (numRead 2 _) (PRA.proj 0 _)) (PRA.proj 1 _) h
  have r := (exprMul (a := v "i") (PRA.proj 0 _) bit).eqTrans ((mul_comm _ _).eqTrans (one_mul _))
  exact (mxNext _ _ _).eqTrans ((maxCong (.eqRefl _) r).eqTrans (maxEq b))
private theorem reject (i x : PTm n) (h : Prf PRAAx Γ (monus (P i) x ≐ succ (pred (monus (P i) x)))) :
    Prf PRAAx Γ (pref (succ i) x ≐ pref i x) := by
  have bit : reads (ctx := ["i","x"]) (Γ := Γ) (leB (powE 2 (v "i")) (v "x")) (push i (fun _ => x)) zero :=
    failLe (call2 powR (numRead 2 _) (PRA.proj 0 _)) (PRA.proj 1 _) h
  have r := (exprMul (a := v "i") (PRA.proj 0 _) bit).eqTrans (mul_zero _)
  exact (mxNext _ _ _).eqTrans ((maxCong (.eqRefl _) r).eqTrans (maxZero _))
private theorem subP {k : Nat} (σ : Env n k) (i : PTm n) : Syn.subst σ (P i) = P (Syn.subst σ i) := by
  change app _ _ = app _ _; congr 1; funext j
  rcases ((by decide : ∀ j : Fin 2, j=0 ∨ j=1) j) with e|e <;> subst j <;> first | rfl | exact PTm.subst_num _ _
private theorem subPref {k : Nat} (σ : Env n k) (i x : PTm n) :
    Syn.subst σ (pref i x) = pref (Syn.subst σ i) (Syn.subst σ x) := by
  change app _ _ = app _ _; congr 1; funext j
  rcases ((by decide : ∀ j : Fin 2, j=0 ∨ j=1) j) with e|e <;> subst j <;> rfl
private abbrev B : Fm PTm 2 := le (pref (Syn.var 0) (Syn.var 1)) (Syn.var 0)
private theorem prefixBound (i x : PTm n) : Prf PRAAx Γ (le (pref i x) i) := by
  have h : Prf PRAAx [] B := by
    apply LeanProofs.IPRA.ind B trivial
    · simp only [B, le, Fm.subst_eq, PTm.subst_monus, PTm.subst_zero, subPref, Syn.subst_var, Syn.inst_zero, Syn.inst_one]
      exact le_congr (mxZ _ _).eqSymm (.eqRefl _) (le_refl _)
    · simp only [B, le, Fm.subst_eq, PTm.subst_monus, PTm.subst_zero, subPref, Syn.subst_var, Syn.repl_zero, repl_one]
      let u : PTm 2 := Syn.var 0
      let v : PTm 2 := Syn.var 1
      have ih : Prf PRAAx [B] (le (pref u v) u) := Prf.hyp0
      refine .orE (zero_or_succ (monus (P u) v)) ?_ ?_
      · exact le_congr (accept u v Prf.hyp0 ih.wk).eqSymm (.eqRefl _) (le_succ_self _)
      · exact le_congr (reject u v Prf.hyp0).eqSymm (.eqRefl _) (le_trans ih.wk (le_succ_self _))
  have out := LeanProofs.IPRA.inst (Γ := Γ) h (pair i x)
  simp only [B, le, Fm.subst_eq, PTm.subst_monus, PTm.subst_zero, subPref, Syn.subst_var] at out
  exact out

private abbrev H : Fm PTm 1 := le (succ (Syn.var 0)) (P (Syn.var 0))
private theorem powerLarge (j : PTm n) : Prf PRAAx Γ (le (succ j) (P j)) := by
  have h : Prf PRAAx [] H := by
    apply LeanProofs.IPRA.ind H trivial
    · simp only [H, le, Fm.subst_eq, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero, subP, Syn.subst_var, Syn.inst_zero]
      exact le_congr (.eqRefl _) (powerZ _).eqSymm (le_refl _)
    · simp only [H, le, Fm.subst_eq, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero, subP, Syn.subst_var, Syn.repl_zero]
      let i : PTm 1 := Syn.var 0
      have ih : Prf PRAAx [H] (le (succ i) (P i)) := Prf.hyp0
      have one : Prf PRAAx [H] (le (num 1) (P i)) := le_trans (sle (zero_le i)) ih
      exact le_congr (succ_eq_add_one _).eqSymm (powStep i).eqSymm
        (le_trans (add_le_add_right (num 1) ih) (add_le_add_left (P i) one))
  have out := LeanProofs.IPRA.inst (Γ := Γ) h (fun _ => j)
  simp only [H, le, Fm.subst_eq, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero, subP, Syn.subst_var] at out
  exact out

private abbrev Lo : Fm PTm 2 :=
  le (P (pref (Syn.var 0) (succ (Syn.var 1)))) (succ (Syn.var 1))
private theorem lowPrefix (i t : PTm n) : Prf PRAAx Γ (le (P (pref i (succ t))) (succ t)) := by
  have h : Prf PRAAx [] Lo := by
    apply LeanProofs.IPRA.ind Lo trivial
    · simp only [Lo, le, Fm.subst_eq, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero, subP, subPref, Syn.subst_var, Syn.inst_zero, Syn.inst_one]
      exact le_congr ((powCong (mxZ _ _)).eqTrans (powerZ _)).eqSymm (.eqRefl _) (sle (zero_le _))
    · simp only [Lo, le, Fm.subst_eq, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero, subP, subPref, Syn.subst_var, Syn.repl_zero, repl_one]
      let i : PTm 2 := Syn.var 0
      let x : PTm 2 := succ (Syn.var 1)
      have ih : Prf PRAAx [Lo] (le (P (pref i x)) x) := Prf.hyp0
      refine .orE (zero_or_succ (monus (P i) x)) ?_ ?_
      · exact le_congr (powCong (accept i x Prf.hyp0 (prefixBound _ _))).eqSymm (.eqRefl _) Prf.hyp0
      · exact le_congr (powCong (reject i x Prf.hyp0)).eqSymm (.eqRefl _) ih.wk
  have out := LeanProofs.IPRA.inst (Γ := Γ) h (pair i t)
  simp only [Lo, le, Fm.subst_eq, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero, subP, subPref, Syn.subst_var] at out
  exact out

private abbrev U (i x : PTm n) : Fm PTm n :=
  (pref (succ i) x ≐ i) ⋎ le (succ x) (P (succ (pref (succ i) x)))
private abbrev Hi : Fm PTm 2 := U (Syn.var 0) (Syn.var 1)
private theorem highPrefix (i x : PTm n) : Prf PRAAx Γ (U i x) := by
  have h : Prf PRAAx [] Hi := by
    apply LeanProofs.IPRA.ind Hi (show Hi.QF from ⟨trivial,trivial⟩)
    · simp only [Hi, U, le, Fm.subst_or, Fm.subst_eq, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero, subP, subPref, Syn.subst_var, Syn.inst_zero, Syn.inst_one]
      apply Prf.orI₁
      apply maxPush (mxZ _ _)
      exact (exprMul (a := v "i") (b := leB (powE 2 (v "i")) (v "x")) (PRA.proj 0 _) (Prf.eqRefl _)).eqTrans (zero_mul _)
    · simp only [Hi, U, le, Fm.subst_or, Fm.subst_eq, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero, subP, subPref, Syn.subst_var, Syn.repl_zero, repl_one]
      let i : PTm 2 := Syn.var 0
      let x : PTm 2 := Syn.var 1
      have ih : Prf PRAAx [Hi] (U i x) := Prf.hyp0
      refine .orE (zero_or_succ (monus (P (succ i)) x)) ?_ ?_
      · exact .orI₁ (accept _ _ Prf.hyp0 (prefixBound _ _))
      · have keep := reject (Γ := (_ :: [Hi])) (succ i) x Prf.hyp0
        have strict := posDiff (a := P (succ i)) (b := x) (Γ := (_ :: [Hi])) Prf.hyp0
        apply Prf.orI₂
        apply le_congr (.eqRefl _) (powCong (congrSucc keep)).eqSymm
        refine .orE ih.wk ?_ Prf.hyp0
        exact le_congr (.eqRefl _) (powCong (congrSucc Prf.hyp0)).eqSymm strict.wk
  have out := LeanProofs.IPRA.inst (Γ := Γ) h (pair i x)
  simp only [Hi, U, le, Fm.subst_or, Fm.subst_eq, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero, subP, subPref, Syn.subst_var] at out
  exact out

/-- The lower floor inequality for every positive input of the literal compiler. -/
theorem logFloorLower (t : PTm n) : Prf PRAAx Γ (le (P (L (succ t))) (succ t)) :=
  le_congr (powCong (readLog _)).eqSymm (.eqRefl _) (lowPrefix _ _)

/-- Strict upper floor inequality, including the totalized input zero. -/
theorem logFloorUpper (x : PTm n) : Prf PRAAx Γ (le (succ x) (P (succ (L x)))) := by
  apply le_congr (.eqRefl _) (powCong (congrSucc (readLog _))).eqSymm
  refine .orE (highPrefix x x) ?_ Prf.hyp0
  exact le_congr (.eqRefl _) (powCong (congrSucc Prf.hyp0)).eqSymm
    (le_trans (le_succ_self _) (powerLarge _))

theorem logFloorZero : Prf PRAAx Γ (L (zero : PTm n) ≐ zero) := by
  refine (readLog _).eqTrans <| maxPush (mxZ _ _) ?_
  exact (exprMul (a := v "i") (b := leB (powE 2 (v "i")) (v "x")) (PRA.proj 0 _) (Prf.eqRefl _)).eqTrans (zero_mul _)

#print axioms logFloorLower
#print axioms logFloorUpper
#print axioms logFloorZero

private abbrev Pos (x : PTm n) : Fm PTm n := le (num 1) x
private theorem positiveMul {x y : PTm n} (h : Prf PRAAx Γ (Pos x)) (g : Prf PRAAx Γ (Pos y)) :
    Prf PRAAx Γ (Pos (x * y)) := by
  exact le_congr (one_mul _) (.eqRefl _)
    (le_trans (mul_le_mul_right (num 1) h) (mul_le_mul_left x g))

private theorem powerNext (b j : PTm n) : Prf PRAAx Γ (power b (succ j) ≐ power b j * b) := by
  let g : PR 3 := binary mulR (.proj 1) (.proj 2)
  let f : PR 2 := .prec (numeral 1) g
  have front (u : PTm n) : Prf PRAAx Γ (power b u ≐ app f (pair u b)) := by
    refine (PRA.comp f _ _).eqTrans (congrApp f ?_)
    intro i; rcases (show i=0 ∨ i=1 by omega) with e|e <;> subst i <;> exact PRA.proj _ _
  exact (front _).eqTrans <| (PRA.precSucc _ _ j (fun _ => b)).eqTrans <|
    (PRA.comp mulR _ _).eqTrans <| (mulRead _).eqTrans <|
      congrMul ((PRA.proj 1 _).eqTrans (front _).eqSymm) (PRA.proj 2 _)
private theorem subPower {k : Nat} (σ : Env n k) (b i : PTm n) :
    Syn.subst σ (power b i) = power (Syn.subst σ b) (Syn.subst σ i) := by
  change app _ _ = app _ _; congr 1; funext j
  rcases ((by decide : ∀ j : Fin 2, j=0 ∨ j=1) j) with e|e <;> subst j <;> rfl
private abbrev PowerPos : Fm PTm 2 := Pos (power (succ (Syn.var 1)) (Syn.var 0))
private theorem powPositive (b j : PTm n) : Prf PRAAx Γ (Pos (power (succ b) j)) := by
  have h : Prf PRAAx [] PowerPos := by
    apply LeanProofs.IPRA.ind PowerPos trivial
    · simp only [PowerPos, Pos, le, Fm.subst_eq, PTm.subst_monus, PTm.subst_succ, PTm.subst_num, PTm.subst_zero, subPower, Syn.subst_var, Syn.inst_zero, Syn.inst_one]
      exact le_congr (.eqRefl _) (powerZ _).eqSymm (le_refl _)
    · simp only [PowerPos, Pos, le, Fm.subst_eq, PTm.subst_monus, PTm.subst_succ, PTm.subst_num, PTm.subst_zero, subPower, Syn.subst_var, Syn.repl_zero, repl_one]
      exact le_congr (.eqRefl _) (powerNext _ _).eqSymm
        (positiveMul (show Prf PRAAx [PowerPos] PowerPos from Prf.hyp0) (sle (zero_le _)))
  have out := LeanProofs.IPRA.inst (Γ := Γ) h (pair j b)
  simp only [PowerPos, Pos, le, Fm.subst_eq, PTm.subst_monus, PTm.subst_succ, PTm.subst_num, PTm.subst_zero, subPower, Syn.subst_var] at out
  exact out

private theorem posIf {c : List String} {a b e : E c} {x : Env c.length n}
    (h : Prf PRAAx Γ (Pos (terms b x))) (g : Prf PRAAx Γ (Pos (terms e x))) :
    Prf PRAAx Γ (Pos (terms (iteE a b e) x)) := by
  refine .orE (zero_or_succ (terms a x)) ?_ ?_
  · exact le_congr (.eqRefl _) (iteZ Prf.hyp0 (.eqRefl _)).eqSymm g.wk
  · exact le_congr (.eqRefl _) (iteS Prf.hyp0 (.eqRefl _)).eqSymm h.wk

private abbrev genericInv {k : Nat} (f : PR (k+1)) : Fm PTm (k+1) :=
  Pos (prodPrefix f count liftEnv)
private theorem posPrefix {k : Nat} (f : PR (k+1))
    (rowPositive : ∀ {m : Nat} {Δ : List (Fm PTm m)} (e : Env (k+1) m), Prf PRAAx Δ (Pos (app f e)))
    (i : PTm n) (x : Env k n) : Prf PRAAx Γ (Pos (prodPrefix f i x)) := by
  let I := genericInv f
  have sub {m : Nat} (σ : Env (k+1) m) : Syn.subst σ (prodPrefix f count liftEnv) =
      prodPrefix f (σ 0) (fun j => σ j.succ) := by
    change app _ _ = app _ _; congr 1; funext a; exact Fin.cases rfl (fun _ => rfl) a
  have base : (fun j : Fin k => Syn.inst (zero : PTm k) j.succ) = Syn.var := by funext j; rfl
  have step : (fun j : Fin k => Syn.repl (succ (count : PTm (k+1))) j.succ) = liftEnv := by funext j; rfl
  have h : Prf PRAAx [] I := by
    apply LeanProofs.IPRA.ind I trivial
    · simp only [I, le, Fm.subst_eq, PTm.subst_monus, PTm.subst_num, PTm.subst_zero, sub]
      change Prf PRAAx [] (le (num 1) (prodPrefix f zero Syn.var))
      exact le_congr (.eqRefl _) (prodZero f _).eqSymm (le_refl _)
    · simp only [I, le, Fm.subst_eq, PTm.subst_monus, PTm.subst_num, PTm.subst_zero, sub]
      change Prf PRAAx [I] (le (num 1) (prodPrefix f (succ count) liftEnv))
      exact le_congr (.eqRefl _) (prodNext _ _ _).eqSymm
        (positiveMul (show Prf PRAAx [I] I from Prf.hyp0) (rowPositive _))
  have out := LeanProofs.IPRA.inst (Γ := Γ) h (push i x)
  simp only [I, le, Fm.subst_eq, PTm.subst_monus, PTm.subst_num, PTm.subst_zero, sub] at out
  exact out

private theorem posProduct {c : List String} (name : String) (b : E c) (r : E (name::c)) (x : Env c.length n)
    (hr : ∀ {m : Nat} {Δ : List (Fm PTm m)} (y : Env (name::c).length m), Prf PRAAx Δ (Pos (terms r y))) :
    Prf PRAAx Γ (Pos (terms (prodTo name b r) x)) :=
  le_congr (.eqRefl _) (prodRead _ _ _ x (terms b x) (.eqRefl _)).eqSymm
    (posPrefix _ hr _ _)

private abbrev ctx := ["d","H","u","v","x"]
private abbrev jr := "j"::"p"::ctx
private abbrev root : E jr := call rootDegree [v "d",v "H",v "u",v "v",v "p",v "j"+1]
private abbrev pf : E jr := powE (v "p") root
private abbrev jrow : E jr := iteE (leB (powE (v "p") (v "j"+1)) (v "x")) pf 1
private abbrev primeRow : E ("p"::ctx) :=
  iteE (call primeCode [v "p"]) (prodTo "j" (call logCode [v "x"]) jrow) 1
private theorem rootAtZero (e : Env 6 n) (z : Prf PRAAx Γ (e 4 ≐ zero)) :
    Prf PRAAx Γ (app rootDegree e ≐ zero) := by
  apply iteZ _ (numRead 0 _)
  apply failLe (numRead 2 _) ((PRA.proj 4 _).eqTrans z) (monus_zero _)
private theorem termPos (x : Env jr.length n) : Prf PRAAx Γ (Pos (terms pf x)) := by
  have hp : reads (ctx := jr) (Γ := Γ) (v "p") x (x 1) := PRA.proj 1 _
  refine .orE (zero_or_succ (x 1)) ?_ ?_
  · have rz : reads (ctx := jr) (Γ := (x 1 ≐ zero)::Γ) root x zero := by
      refine (PRA.comp rootDegree _ _).eqTrans (rootAtZero _ ?_)
      exact hp.wk.eqTrans Prf.hyp0
    exact le_congr (.eqRefl _) ((call2 powR hp.wk rz).eqTrans (powerZ _)).eqSymm (le_refl _)
  · exact le_congr (.eqRefl _) (call2 powR (hp.wk.eqTrans Prf.hyp0) (Prf.eqRefl _)).eqSymm
      (powPositive _ _)
private theorem jrowPos (x : Env jr.length n) : Prf PRAAx Γ (Pos (terms jrow x)) :=
  posIf (termPos x) (le_congr (.eqRefl _) (numRead 1 _).eqSymm (le_refl _))
private theorem primeRowPos (x : Env ("p"::ctx).length n) : Prf PRAAx Γ (Pos (terms primeRow x)) :=
  posIf (posProduct _ _ _ _ jrowPos) (le_congr (.eqRefl _) (numRead 1 _).eqSymm (le_refl _))

open RiemannIPRA
theorem primeProductPositive (x : Env 5 n) : Prf PRAAx Γ (le (num 1) (app primeProduct x)) :=
  posProduct "p" (v "x"+1) primeRow x primeRowPos

private theorem logOfProduct (x : Env 5 n) : Prf PRAAx Γ (app logProduct x ≐ L (app primeProduct x)) := by
  apply call1 logCode
  refine (PRA.comp primeProduct _ _).eqTrans (congrApp primeProduct ?_)
  intro i; rcases ((by decide : ∀ i : Fin 5, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) i) with h|h|h|h|h <;>
    subst i <;> exact PRA.proj _ _
private theorem logCong {a b : PTm n} (h : Prf PRAAx Γ (a ≐ b)) : Prf PRAAx Γ (L a ≐ L b) :=
  congrApp logCode (fun _ => h)

/-- The two floor inequalities applied to the actual packet and its actual integer product. -/
theorem primeProductFloors (x : Env 5 n) :
    Prf PRAAx Γ ((le (P (app logProduct x)) (app primeProduct x)) ⋏
      (le (succ (app primeProduct x)) (P (succ (app logProduct x))))) := by
  let z := app primeProduct x
  have pos : Prf PRAAx Γ (Pos z) := primeProductPositive _
  have step : Prf PRAAx Γ (z ≐ succ (monus z (num 1))) :=
    (eq_add_of_le pos).eqTrans ((succ_add _ _).eqTrans (congrSucc (zero_add _)))
  exact .andI
    (le_congr (powCong ((logOfProduct x).eqTrans (logCong step))).eqSymm step.eqSymm (logFloorLower _))
    (le_congr (.eqRefl _) (powCong (congrSucc (logOfProduct x))).eqSymm (logFloorUpper z))

#print axioms primeProductPositive
#print axioms primeProductFloors

private abbrev PowAdd : Fm PTm 2 :=
  P (Syn.var 0 + Syn.var 1) ≐ P (Syn.var 0) * P (Syn.var 1)
private theorem powAdd (a b : PTm n) : Prf PRAAx Γ (P (a+b) ≐ P a * P b) := by
  have h : Prf PRAAx [] PowAdd := by
    apply LeanProofs.IPRA.ind PowAdd trivial
    · simp only [PowAdd, Fm.subst_eq, subP, PTm.subst_add, PTm.subst_mul, Syn.subst_var, Syn.inst_zero, Syn.inst_one]
      exact (powCong (zero_add _)).eqTrans ((congrMul (powerZ _) (.eqRefl _)).eqTrans (one_mul _)).eqSymm
    · simp only [PowAdd, Fm.subst_eq, subP, PTm.subst_add, PTm.subst_mul, Syn.subst_var, Syn.repl_zero, repl_one]
      let a : PTm 2 := Syn.var 0
      let b : PTm 2 := Syn.var 1
      have ih : Prf PRAAx [PowAdd] PowAdd := Prf.hyp0
      exact (powCong (succ_add _ _)).eqTrans <| (powStep _).eqTrans <|
        (congrAdd ih ih).eqTrans <| (add_mul (P a) (P a) (P b)).eqSymm.eqTrans
          (congrMul (powStep a).eqSymm (.eqRefl _))
  have out := LeanProofs.IPRA.inst (Γ := Γ) h (pair a b)
  simp only [PowAdd, Fm.subst_eq, subP, PTm.subst_add, PTm.subst_mul, Syn.subst_var] at out
  exact out

private theorem Ppos (a : PTm n) : Prf PRAAx Γ (Pos (P a)) := powPositive (num 1) a
private theorem Pmono {a b : PTm n} (h : Prf PRAAx Γ (le a b)) :
    Prf PRAAx Γ (le (P a) (P b)) := by
  let d := monus b a
  have lift := mul_le_mul_left (P a) (Ppos (Γ := Γ) d)
  exact le_congr ((mul_comm _ _).eqTrans (one_mul _))
    ((powCong (eq_add_of_le h)).eqTrans (powAdd a d)).eqSymm lift
private theorem impossible {x : PTm n} (h : Prf PRAAx Γ (le (succ x) x)) (z : Fm PTm n) : Prf PRAAx Γ z :=
  succ_ne_zero' z (((congrMonus (succ_eq_add_one _) (.eqRefl _)).eqTrans (add_monus' _ _)).eqSymm.eqTrans h)
private theorem reflectBits {a b : PTm n} (h : Prf PRAAx Γ (le (succ (P a)) (P (succ b)))) :
    Prf PRAAx Γ (le a b) := by
  refine .orE (zero_or_succ (monus a b)) Prf.hyp0 ?_
  exact impossible (le_trans h.wk (Pmono (posDiff Prf.hyp0))) _
private theorem strictMul {a b c : PTm n} (h : Prf PRAAx Γ (le (succ a) b)) (hc : Prf PRAAx Γ (Pos c)) :
    Prf PRAAx Γ (le (succ (a*c)) (b*c)) := by
  have s := le_congr (succ_eq_add_one _).eqSymm (succ_mul _ _).eqSymm (add_le_add_left (a*c) hc)
  exact le_trans s (mul_le_mul_right _ h)
private theorem squareUp {a b : PTm n} (h : Prf PRAAx Γ (le (succ a) b)) (hb : Prf PRAAx Γ (Pos b)) :
    Prf PRAAx Γ (le (succ (a*a)) (b*b)) :=
  le_trans (sle (mul_le_mul_left a (le_trans (le_succ_self _) h))) (strictMul h hb)

/-- From two integer comparisons between positive raw values, recover the
signed bounds consumed by the packet. T and U can be any two packet inputs. -/
theorem rawSigned (T U : Env 5 n) (e : PTm n)
    (forward : Prf PRAAx Γ (le ((app primeProduct T)+(app primeProduct T))
      (((app primeProduct U)*(app primeProduct U))*P e)))
    (backward : Prf PRAAx Γ (le ((app primeProduct U)*(app primeProduct U)) ((app primeProduct T)*P e))) :
    Prf PRAAx Γ ((le (app logProduct T) ((app logProduct U + app logProduct U)+e)) ⋏
      (le (app logProduct U + app logProduct U) (app logProduct T+e))) := by
  let A := app primeProduct T
  let B := app primeProduct U
  let a := app logProduct T
  let b := app logProduct U
  have fa := primeProductFloors (Γ := Γ) T
  have fb := primeProductFloors (Γ := Γ) U
  have bLow : Prf PRAAx Γ (le (P (b+b)) (B*B)) :=
    le_congr (powAdd b b).eqSymm (.eqRefl _) (le_trans
      (mul_le_mul_right (P b) (Prf.andE₁ fb)) (mul_le_mul_left B (Prf.andE₁ fb)))
  have bHigh := squareUp (Prf.andE₂ fb) (Ppos _)
  have aDouble : Prf PRAAx Γ (le (P (succ a)) (A+A)) :=
    le_congr (powStep _).eqSymm (.eqRefl _) (le_trans
      (add_le_add_right (P a) (Prf.andE₁ fa)) (add_le_add_left A (Prf.andE₁ fa)))
  have up := le_trans (sle (le_trans aDouble forward)) (strictMul bHigh (Ppos e))
  have index : Prf PRAAx Γ (succ b + succ b + e ≐ succ (succ ((b+b)+e))) :=
    (congrAdd ((succ_add _ _).eqTrans (congrSucc (add_succ _ _))) (.eqRefl _)).eqTrans
      ((succ_add _ _).eqTrans (congrSucc (succ_add _ _)))
  have endUp : Prf PRAAx Γ (P (succ (succ ((b+b)+e))) ≐ (P (succ b)*P (succ b))*P e) :=
    (powCong index.eqSymm).eqTrans ((powAdd _ _).eqTrans (congrMul (powAdd _ _) (.eqRefl _)))
  have ex := reflectBits (le_congr (.eqRefl _) endUp.eqSymm up)
  have down := le_trans (sle (le_trans bLow backward)) (strictMul (Prf.andE₂ fa) (Ppos e))
  have endDown : Prf PRAAx Γ (P (succ (a+e)) ≐ P (succ a)*P e) :=
    (powCong (succ_add _ _).eqSymm).eqTrans (powAdd _ _)
  exact .andI ((succ_monus_succ _ _).eqSymm.eqTrans ex) (reflectBits (le_congr (.eqRefl _) endDown.eqSymm down))

#print axioms rawSigned
end GRHPort.LogFloor
