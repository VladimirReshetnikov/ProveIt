import LinearDivisors
namespace GRHPort.Scan
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)
open scoped Fm
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
variable {n k : Nat} {Γ : List (Fm PTm n)} {ctx : List String}

private theorem isBit (a : PTm n) : Prf PRAAx Γ (le (app isZeroR (fun _ => a)) (num 1)) := by
  refine .orE (zero_or_succ a) ?_ ?_
  · have e := (congrApp (Γ := (a ≐ zero)::Γ) isZeroR (fun _ => Prf.hyp0)).eqTrans (isZ (n := n))
    exact le_congr e.eqSymm (.eqRefl _) (le_refl _)
  · have e := (congrApp (Γ := (a ≐ succ (pred a))::Γ) isZeroR (fun _ => Prf.hyp0)).eqTrans (isS (pred a))
    exact le_congr e.eqSymm (.eqRefl _) (zero_le _)

private theorem clipBit (a : PTm n) : Prf PRAAx Γ (le (app clipR (fun _ => a)) (num 1)) := by
  refine .orE (zero_or_succ a) ?_ ?_
  · have uz : (fun _ : Fin 1 => (zero : PTm n)) = push zero emp := by
      funext i; have h : i=0 := by omega
      subst i; rfl
    have cz : Prf PRAAx ((a ≐ zero)::Γ) (app clipR (fun _ => (zero : PTm n)) ≐ zero) := by
      rw [uz]; exact PRA.precZero .zero _ Fin.elim0
    have e := (congrApp clipR (fun _ => Prf.hyp0)).eqTrans cz
    exact le_congr e.eqSymm (.eqRefl _) (zero_le _)
  · have e := (congrApp (Γ := (a ≐ succ (pred a))::Γ) clipR (fun _ => Prf.hyp0)).eqTrans (clipS (pred a))
    exact le_congr e.eqSymm (.eqRefl _) (le_refl _)

private abbrev bitScan (f : PR (k+1)) : PR (k+1) :=
  .prec zeroR (.comp clipR (fun _ => binary addR (.proj 1) (atStep f)))

private theorem anyBit (f : PR (k+1)) (i : PTm n) (x : Env k n) :
    Prf PRAAx Γ (le (app (bitScan f) (push i x)) (num 1)) := by
  refine .orE (zero_or_succ i) ?_ ?_
  · have cg : Prf PRAAx ((i ≐ zero)::Γ) (app (bitScan f) (push i x) ≐ app (bitScan f) (push zero x)) := by
      apply congrApp; intro j; exact Fin.cases Prf.hyp0 (fun _ => .eqRefl _) j
    exact le_congr (cg.eqTrans ((PRA.precZero _ _ x).eqTrans (zeroK_eq _))).eqSymm (.eqRefl _) (zero_le _)
  · have cg : Prf PRAAx ((i ≐ succ (pred i))::Γ)
        (app (bitScan f) (push i x) ≐ app (bitScan f) (push (succ (pred i)) x)) := by
      apply congrApp; intro j; exact Fin.cases Prf.hyp0 (fun _ => .eqRefl _) j
    exact le_congr (cg.eqTrans ((PRA.precSucc _ _ _ _).eqTrans (PRA.comp clipR _ _))).eqSymm
      (.eqRefl _) (clipBit _)

private theorem anyBound (name : String) (b : E ctx) (s : E (name::ctx)) (x : Env ctx.length n) :
    Prf PRAAx Γ (le (terms (anyTo name b s) x) (num 1)) :=
  le_congr (ofBound (bitScan (program _ s)) _ x (terms b x) (.eqRefl _)).eqSymm
    (.eqRefl _) (anyBit _ _ _)

theorem dividesBit (x : Env 5 n) : Prf PRAAx Γ (le (app divides x) (num 1)) := by
  let c := ["p","e","a","d","w"]
  let l : E c := leB (v "e") (v "d")
  let r : E c := anyTo "b" (powE (v "p") (v "d"-v "e")) <|
      call productEquals [v "p",v "e",v "a",v "d"-v "e",v "b",v "w"]
  have lhs : Prf PRAAx Γ (le (terms l x) (num 1)) :=
    le_congr (call1 isZeroR (.eqRefl _)).eqSymm (.eqRefl _) (isBit _)
  have rhs : Prf PRAAx Γ (le (terms r x) (num 1)) := anyBound _ _ _ _
  have prod1 := mul_le_mul_right (terms r x) lhs
  have prod2 := le_congr (.eqRefl _) (one_mul _) prod1
  exact le_congr (exprMul (Prf.eqRefl (terms l x)) (Prf.eqRefl (terms r x))).eqSymm
    (.eqRefl _) (le_trans prod2 rhs)

private theorem subCount {k : Nat} (σ : Env n k) (j p d w : PTm n) :
    Syn.subst σ (wordSum (program _ strippedBody) j p d w) =
      wordSum (program _ strippedBody) (Syn.subst σ j) (Syn.subst σ p) (Syn.subst σ d) (Syn.subst σ w) := by
  change app _ _ = app _ _
  congr 1; funext i
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 :=
    (by decide : ∀ j : Fin 6, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5) i
  rcases h with e|e|e|e|e|e <;> subst i <;> first | rfl | exact PTm.subst_zero _ | exact PTm.subst_num _ _

private abbrev W : Fm PTm 4 :=
    le (wordSum (program _ strippedBody) (Syn.var 0) (Syn.var 1) (Syn.var 2) (Syn.var 3)) (Syn.var 0)

theorem wordBound (j p d w : PTm n) :
    Prf PRAAx Γ (le (wordSum (program _ strippedBody) j p d w) j) := by
  let f := program _ strippedBody
  have h : Prf PRAAx [] W := by
    apply LeanProofs.IPRA.ind W trivial
    · simp only [W, le, Fm.subst_eq, PTm.subst_monus, subCount, Syn.subst_var, Syn.inst_zero, Syn.inst_one, inst_two, inst_three, PTm.subst_zero]
      exact le_congr (sumZero f _).eqSymm (.eqRefl _) (le_refl _)
    · simp only [W, le, Fm.subst_eq, PTm.subst_monus, subCount, Syn.subst_var, Syn.repl_zero, repl_one, repl_two, repl_three, PTm.subst_zero]
      let i : PTm 4 := Syn.var 0
      let x := params (Syn.var 1 : PTm 4) (Syn.var 2) (Syn.var 3)
      have ih : Prf PRAAx [W] (le (sumPrefix f i x) i) := Prf.hyp0
      have bt : Prf PRAAx [W] (le (app f (push i x)) (num 1)) :=
        le_congr (PRA.comp divides _ _).eqSymm (.eqRefl _) (dividesBit _)
      have inc := le_trans (add_le_add_right _ ih) (add_le_add_left i bt)
      exact le_congr (sumNext f i x).eqSymm (succ_eq_add_one i).eqSymm inc
  have out := LeanProofs.IPRA.inst (Γ := Γ) h (env4 j p d w)
  simp only [W, le, Fm.subst_eq, PTm.subst_monus, subCount, Syn.subst_var, PTm.subst_zero] at out
  exact out

theorem firstPowerBound (p0 i H u b : PTm n) :
    let p := succ (succ p0)
    Prf PRAAx Γ (le (app rootDegree (six (succ i) H u b p (num 1))) p) :=
  le_congr (rootOne p0 i H u b).eqSymm (.eqRefl _) (wordBound _ _ _ _)
#print axioms firstPowerBound
end GRHPort.Scan
