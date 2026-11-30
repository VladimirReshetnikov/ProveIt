import FirstLayer
namespace GRHPort.Scan
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus)
open scoped Fm
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
variable {n k : Nat} {Γ : List (Fm PTm n)} {ctx : List String} {x : Env ctx.length n}

theorem iteZ {a b c : E ctx} {v : PTm n}
    (ha : reads (Γ := Γ) a x zero) (hc : reads (Γ := Γ) c x v) :
    reads (Γ := Γ) (iteE a b c) x v := by
  have uz : (fun _ : Fin 1 => (zero : PTm n)) = push zero emp := by
    funext i; have h : i=0 := by omega
    subst i; rfl
  have clipZ : Prf PRAAx Γ (app clipR (fun _ => (zero : PTm n)) ≐ zero) := by
    rw [uz]; exact PRA.precZero .zero _ Fin.elim0
  have yes := (exprMul ((call1 clipR ha).eqTrans clipZ) (Prf.eqRefl (terms b x))).eqTrans (zero_mul _)
  have no := (exprMul ((call1 isZeroR ha).eqTrans isZ) hc).eqTrans (one_mul _)
  exact (exprAdd yes no).eqTrans (zero_add _)

abbrev three (p e a : PTm n) : Env 3 n := push p (push e (fun _ => a))
abbrev five (p e a d w : PTm n) : Env 5 n := push p (push e (push a (push d (fun _ => w))))
abbrev six (d H u v p k : PTm n) : Env 6 n := push d (push H (push u (push v (push p (fun _ => k)))))

private theorem allZero {ctx : List String} (name : String) (b : E ctx) (body : E (name::ctx))
    (e : Env ctx.length n) (hb : reads (Γ := Γ) b e zero) :
    reads (Γ := Γ) (allTo name b body) e (num 1) := by
  exact (ofBound _ _ _ zero hb).eqTrans <| (PRA.precZero _ _ _).eqTrans (numRead 1 _)

theorem irredOne (p a : PTm n) :
    Prf PRAAx Γ (app irred (three p (num 1) a) ≐ num 1) := by
  apply Prf.eqTrans _ (one_mul _)
  apply exprMul
  · exact topLe (numRead 1 _) (PRA.proj 1 _) (monus_self _)
  · apply allZero; exact (exprSub (PRA.proj 1 _) (numRead 1 _)).eqTrans (monus_self _)

private theorem powOne (p : PTm n) : Prf PRAAx Γ (app powR (pair p (num 1)) ≐ p) := by
  let g : PR 3 := binary mulR (.proj 1) (.proj 2)
  let f : PR 2 := .prec (numeral 1) g
  refine (PRA.comp f _ _).eqTrans <| Prf.eqTrans (congrApp f (us := pair (num 1) p) ?_) ?_
  · intro i; have hi : i=0 ∨ i=1 := by omega
    rcases hi with h|h <;> subst i <;> exact PRA.proj _ _
  · refine (PRA.precSucc (numeral 1) g zero (fun _ => p)).eqTrans <|
      (PRA.comp mulR _ _).eqTrans <| (mulRead _).eqTrans ?_
    exact (congrMul ((PRA.proj 1 _).eqTrans <| (PRA.precZero _ _ _).eqTrans (numRead 1 _))
      (PRA.proj 2 _)).eqTrans (one_mul _)

private abbrev idx : List String := ["a","t","p","k","d","w"]
abbrev fullBody : E idx :=
  call irred [v "p",v "t"+1,v "a"] * call divides [v "p",v "t"+1,v "a",v "d",v "w"]
abbrev strippedBody : E idx := call divides [v "p",1,v "a",v "d",v "w"]
abbrev params (p d w : PTm n) : Env 5 n := push zero (env4 p (num 1) d w)
abbrev wordSum (f : PR 6) (i p d w : PTm n) := sumPrefix f i (params p d w)

private theorem sameWord (a p d w : PTm n) :
    Prf PRAAx Γ (terms fullBody (push a (params p d w)) ≐
      terms strippedBody (push a (params p d w))) := by
  let env := push a (params p d w)
  have t : reads (ctx := idx) (Γ := Γ) (v "t"+1) env (num 1) :=
    (exprAdd (PRA.proj 1 _) (numRead 1 _)).eqTrans (zero_add _)
  have irr : reads (ctx := idx) (Γ := Γ) (call irred [v "p",v "t"+1,v "a"]) env (num 1) := by
    refine (PRA.comp irred _ _).eqTrans <| Prf.eqTrans (congrApp irred (us := three p (num 1) a) ?_) (irredOne _ _)
    intro i; have h : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases h with e|e|e <;> subst i <;> first | exact t | exact PRA.proj _ _
  have changeDegree : reads (ctx := idx) (Γ := Γ) (call divides [v "p",v "t"+1,v "a",v "d",v "w"])
      env (terms strippedBody env) := by
    refine (PRA.comp divides _ _).eqTrans <| Prf.eqTrans (congrApp divides ?_) (PRA.comp divides _ _).eqSymm
    intro i; have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases h with e|e|e|e|e <;> subst i <;> first | exact .eqRefl _ | exact t.eqTrans (numRead 1 _).eqSymm
  exact (exprMul irr changeDegree).eqTrans (one_mul _)

private theorem subWords {k : Nat} (σ : Env n k) (f : PR 6) (j p d w : PTm n) :
    Syn.subst σ (wordSum f j p d w) =
      wordSum f (Syn.subst σ j) (Syn.subst σ p) (Syn.subst σ d) (Syn.subst σ w) := by
  change app _ _ = app _ _
  congr 1; funext i
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := (by decide : ∀ j : Fin 6, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5) i
  rcases h with e|e|e|e|e|e <;> subst i <;> first | rfl | exact PTm.subst_zero _ | exact PTm.subst_num _ _

private abbrev wordF (f g : PR 6) : Fm PTm 4 :=
  wordSum f (Syn.var 0) (Syn.var 1) (Syn.var 2) (Syn.var 3) ≐
    wordSum g (Syn.var 0) (Syn.var 1) (Syn.var 2) (Syn.var 3)
private theorem prefixWords (j p d w : PTm n) :
    Prf PRAAx Γ (wordSum (program _ fullBody) j p d w ≐ wordSum (program _ strippedBody) j p d w) := by
  let f := program _ fullBody
  let g := program _ strippedBody
  have h : Prf PRAAx [] (wordF f g) := by
    apply LeanProofs.IPRA.ind _ (show (wordF f g).QF from trivial)
    · simp only [wordF, Fm.subst_eq, subWords, Syn.subst_var, Syn.inst_zero, Syn.inst_one, inst_two, inst_three]
      exact (sumZero f _).eqTrans (sumZero g _).eqSymm
    · simp only [wordF, Fm.subst_eq, subWords, Syn.subst_var, Syn.repl_zero, repl_one, repl_two, repl_three]
      exact (sumNext f _ _).eqTrans <| (congrAdd Prf.hyp0 (sameWord _ _ _ _)).eqTrans (sumNext g _ _).eqSymm
  have out := LeanProofs.IPRA.inst (Γ := Γ) h (env4 j p d w)
  simp only [wordF, Fm.subst_eq, subWords, Syn.subst_var] at out
  exact out

/-- The counting bound is exactly p. At each a, the only summand is the
original compiled divides(p,1,a,d,w) value. -/
abbrev linearDivisors (p d w : PTm n) := wordSum (program _ strippedBody) p p d w
theorem countLinear (p d w : PTm n) : Prf PRAAx Γ (headAt p d w ≐ linearDivisors p d w) := by
  refine (sumRead _ _ _ _ p ?_).eqTrans (prefixWords _ _ _ _)
  exact (call2 powR (PRA.proj 1 _) ((exprAdd (PRA.proj 0 _) (numRead 1 _)).eqTrans (zero_add _))).eqTrans (powOne p)

abbrev residue (d H u v p : PTm n) := app residueWord (five d H u v p)
theorem rootOne (p0 i H u b : PTm n) :
    let p := succ (succ p0)
    let d := succ i
    Prf PRAAx Γ (app rootDegree (six d H u b p (num 1)) ≐ linearDivisors p d (residue d H u b p)) := by
  dsimp only
  let p := succ (succ p0)
  let d := succ i
  let env := six d H u b p (num 1)
  apply iteS (u := zero)
  · exact topLe (numRead 2 _) (PRA.proj 4 _) ((succ_monus_succ _ _).eqTrans <| (succ_monus_succ _ _).eqTrans (zero_monus _))
  apply iteZ
  · exact unequalSZ (PRA.proj 5 _) (numRead 0 _)
  have rwrd : reads (ctx := ["d","H","u","v","p","k"]) (Γ := Γ)
      (call residueWord [v "d",v "H",v "u",v "v",v "p"]) env (residue d H u b p) := by
    refine (PRA.comp residueWord _ _).eqTrans (congrApp residueWord ?_)
    intro j; have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
    rcases h with q|q|q|q|q <;> subst j <;> exact PRA.proj _ _
  refine (PRA.comp factorSum _ _).eqTrans <| Prf.eqTrans
    (congrApp factorSum (us := env4 p (num 1) d (residue d H u b p)) ?_) ?_
  · intro j; have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases h with q|q|q|q <;> subst j <;> first | exact rwrd | exact PRA.proj _ _
  · exact (factorOne _ _ _).eqTrans (countLinear _ _ _)

#print axioms irredOne
#print axioms rootOne
end GRHPort.Scan
