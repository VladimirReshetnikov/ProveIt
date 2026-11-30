import RootOfUnity
namespace GRHPort.FactorWitness
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)
open GRHPort.Scan GRHPort.Division GRHPort.RadixWitness GRHPort.RootOfUnity
open scoped Fm
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
variable {n k : Nat} {Γ : List (Fm PTm n)} {ctx : List String} {x : Env ctx.length n}
private abbrev one : PTm n := num 1
private abbrev anyP (f : PR (k+1)) : PR (k+1) := .prec zeroR (.comp clipR (fun _ => binary addR (.proj 1) (atStep f)))
private abbrev at' (f : PR (k+1)) (i : PTm n) (u : Env k n) := app f (push i u)
private theorem anyNext (f : PR (k+1)) (i : PTm n) (u : Env k n) : Prf PRAAx Γ
    (at' (anyP f) (succ i) u ≐ app clipR (fun _ => at' (anyP f) i u + at' f i u)) := by
  refine (PRA.precSucc _ _ i u).eqTrans <| (PRA.comp clipR _ _).eqTrans <| congrApp clipR ?_
  intro j
  exact (PRA.comp addR _ _).eqTrans ((addRead _).eqTrans (congrAdd (PRA.proj 1 _) (stepRead _ _ _ _)))

private theorem changeIndex (f : PR (k+1)) (u : Env k n) {i j : PTm n} (eq : Prf PRAAx Γ (i ≐ j)) :
    Prf PRAAx Γ (at' f i u ≐ at' f j u) := congrApp _ (fun t => Fin.cases eq (fun _ => .eqRefl _) t)
private theorem subAt {l : Nat} (σ : Env n l) (f : PR (k+1)) (i : PTm n) (u : Env k n) :
    Syn.subst σ (at' f i u) = at' f (Syn.subst σ i) (fun j => Syn.subst σ (u j)) := by
  change app _ _ = app _ _; congr 1; funext j; exact Fin.cases rfl (fun _ => rfl) j
private abbrev tailEnv : Env k (k+2) := fun j => Syn.var j.succ.succ
private abbrev inv (f : PR (k+1)) : Fm PTm (k+2) :=
  le (succ (Syn.var 1)) (Syn.var 0) ⟶ (at' f (Syn.var 1) tailEnv ≐ one) ⟶ (at' (anyP f) (Syn.var 0) tailEnv ≐ one)

/-- A known successful row makes a bounded existential scan true at every
later prefix. The guard is quantifier-free even for rows using complex PR programs. -/
theorem someWitness (f : PR (k+1)) (j i : PTm n) (u : Env k n)
    (lt : Prf PRAAx Γ (le (succ j) i)) (row : Prf PRAAx Γ (at' f j u ≐ one)) :
    Prf PRAAx Γ (at' (anyP f) i u ≐ one) := by
  have all : Prf PRAAx [] (inv f) := by
    apply LeanProofs.IPRA.ind (inv f) (show (inv f).QF from ⟨trivial,trivial,trivial⟩)
    · simp only [inv,le,Fm.subst_imp,Fm.subst_eq,PTm.subst_monus,PTm.subst_succ,PTm.subst_num,PTm.subst_zero,subAt,Syn.subst_var,Syn.inst_zero,Syn.inst_one]
      apply Prf.impI
      exact succ_ne_zero' _ ((monus_zero _).eqSymm.eqTrans Prf.hyp0)
    · simp only [inv,le,Fm.subst_imp,Fm.subst_eq,PTm.subst_monus,PTm.subst_succ,PTm.subst_num,PTm.subst_zero,subAt,Syn.subst_var,Syn.repl_zero,repl_one]
      apply Prf.impI; apply Prf.impI
      let j : PTm (k+2) := Syn.var 1
      let t : PTm (k+2) := Syn.var 0
      let S := le (succ j) (succ t)
      let W := at' f j tailEnv ≐ one
      let Δ := W :: S :: [inv f]
      have cmp : Prf PRAAx Δ (le j t) := (succ_monus_succ _ _).eqSymm.eqTrans Prf.hyp1
      have hit : Prf PRAAx Δ W := Prf.hyp0
      have ih : Prf PRAAx Δ (inv f) := (show Prf PRAAx [inv f] (inv f) from Prf.hyp0).wk.wk
      apply Prf.eqTrans (anyNext _ _ _)
      refine .orE (lt_or_eq_of_le cmp) ?_ ?_
      · have prev := Prf.impE (.impE ih.wk (show Prf PRAAx ((LeanProofs.IPRA.lt j t)::Δ) (le (succ j) t) from Prf.hyp0)) hit.wk
        exact (congrApp clipR (fun _ => (congrAdd prev (.eqRefl _)).eqTrans ((succ_add _ _).eqTrans (congrSucc (zero_add _))))).eqTrans (clipS _)
      · have now := (changeIndex f tailEnv (show Prf PRAAx ((j ≐ t)::Δ) (t ≐ j) from Prf.hyp0.eqSymm)).eqTrans hit.wk
        exact (congrApp clipR (fun _ => (congrAdd (.eqRefl _) now).eqTrans (succ_eq_add_one _).eqSymm)).eqTrans (clipS _)
  have out := LeanProofs.IPRA.inst (Γ := Γ) all (push i (push j u))
  simp only [inv,le,Fm.subst_imp,Fm.subst_eq,PTm.subst_monus,PTm.subst_succ,PTm.subst_num,PTm.subst_zero,subAt,Syn.subst_var] at out
  exact .impE (.impE out lt) row

private theorem callSix (f : PR 6) {a b c d e g : E ctx} {A B C D E G : PTm n}
    (ha : reads (Γ := Γ) a x A) (hb : reads (Γ := Γ) b x B) (hc : reads (Γ := Γ) c x C) (hd : reads (Γ := Γ) d x D)
    (he : reads (Γ := Γ) e x E) (hg : reads (Γ := Γ) g x G) :
    reads (Γ := Γ) (call f [a,b,c,d,e,g]) x (app f (six A B C D E G)) := by
  refine (PRA.comp f _ _).eqTrans (congrApp f ?_); intro i
  rcases ((by decide : ∀ i : Fin 6, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5) i) with h|h|h|h|h|h <;> subst i <;> assumption

private abbrev ctxD := ["p","e","a","d","w"]
private abbrev compare : E ("b"::ctxD) := call productEquals [v "p",v "e",v "a",v "d"-v "e",v "b",v "w"]
private abbrev p (s : PTm n) := succ (succ s)
private abbrev ed (s h : PTm n) := five (p s) one (succ s) (succ h) (succ s)

/-- X-1 is accepted in the actual monic-divisor predicate for X^(h+1)-1
for every p>=2, including composite bases. -/
theorem dividesCyclo (s h : PTm n) : Prf PRAAx Γ (app divides (ed s h) ≐ one) := by
  let env := ed s h
  let w := repunit (p s) h
  have which : reads (Γ := Γ) (v "d"-v "e" : E ctxD) env h :=
    (exprSub (PRA.proj 3 _) (PRA.proj 1 _)).eqTrans ((succ_monus_succ _ _).eqTrans (monus_zero _))
  have hit : Prf PRAAx Γ (at' (program _ compare) w env ≐ one) :=
    (callSix _ (PRA.proj 1 _) (PRA.proj 2 _) (PRA.proj 3 _)
      ((exprSub (PRA.proj 4 _) (PRA.proj 2 _)).eqTrans ((succ_monus_succ _ _).eqTrans (monus_zero _)))
      (PRA.proj 0 _) (PRA.proj 5 _)).eqTrans (geometricProduct s h)
  have existsRow := someWitness (program _ compare) w (power (p s) h) env (repunitFits s h) hit
  have range : reads (Γ := Γ) (powE (PacketLanguage.v "p") (PacketLanguage.v "d"-PacketLanguage.v "e") : E ctxD) env (power (p s) h) :=
    call2 powR (PRA.proj 0 _) which
  have a := (ofBound (anyP (program _ compare)) _ env _ range).eqTrans existsRow
  exact (exprMul (topLe (PRA.proj 1 _) (PRA.proj 3 _) ((succ_monus_succ _ _).eqTrans (zero_le _))) a).eqTrans (one_mul _)

private theorem callFive (f : PR 5) {a b c d e : E ctx} {A B C D E : PTm n}
    (ha : reads (Γ := Γ) a x A) (hb : reads (Γ := Γ) b x B) (hc : reads (Γ := Γ) c x C) (hd : reads (Γ := Γ) d x D)
    (he : reads (Γ := Γ) e x E) : reads (Γ := Γ) (call f [a,b,c,d,e]) x (app f (five A B C D E)) := by
  refine (PRA.comp f _ _).eqTrans (congrApp f ?_); intro i
  rcases ((by decide : ∀ i : Fin 5, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4) i) with h|h|h|h|h <;> subst i <;> assumption

/-- The original positive-degree first-power root count is at least one
uniformly in the polynomial degree and the base p>=2. -/
theorem positiveCycloFirst (s h : PTm n) : Prf PRAAx Γ
    (le one (app rootDegree (six (succ h) zero zero one (p s) one))) := by
  have last : Prf PRAAx Γ (terms strippedBody (push (succ s) (params (p s) (succ h) (succ s))) ≐ one) :=
    (callFive _ (PRA.proj 2 _) (numRead 1 _) (PRA.proj 0 _) (PRA.proj 4 _) (PRA.proj 5 _)).eqTrans (dividesCyclo s h)
  have eq := (cycloFirst (Γ := Γ) s h).eqTrans ((sumNext _ _ _).eqTrans (congrAdd (.eqRefl _) last))
  exact le_congr (.eqRefl _) eq.eqSymm (le_add_left _ _)

private theorem subSum {l : Nat} (σ : Env n l) (f : PR (k+1)) (i : PTm n) (u : Env k n) :
    Syn.subst σ (sumPrefix f i u) = sumPrefix f (Syn.subst σ i) (fun j => Syn.subst σ (u j)) := by
  change app _ _ = app _ _; congr 1; funext j; exact Fin.cases rfl (fun _ => rfl) j
private abbrev SI (f : PR (k+1)) : Fm PTm (k+1) := le (sumPrefix f one liftEnv) (sumPrefix f (succ count) liftEnv)
private theorem firstLe (f : PR (k+1)) (j : PTm n) (u : Env k n) :
    Prf PRAAx Γ (le (sumPrefix f one u) (sumPrefix f (succ j) u)) := by
  have all : Prf PRAAx [] (SI f) := by
    apply LeanProofs.IPRA.ind _ (show (SI f).QF from trivial)
    · simp only [SI,le,Fm.subst_eq,PTm.subst_monus,PTm.subst_zero,PTm.subst_succ,PTm.subst_num,subSum,count,Syn.subst_var,Syn.inst_zero]
      exact le_refl _
    · simp only [SI,le,Fm.subst_eq,PTm.subst_monus,PTm.subst_zero,PTm.subst_succ,PTm.subst_num,subSum,count,Syn.subst_var,Syn.repl_zero]
      refine le_trans (show Prf PRAAx [SI f] (SI f) from Prf.hyp0) ?_
      exact le_congr (.eqRefl _) (sumNext _ _ _).eqSymm (le_add_right _ _)
  have out := LeanProofs.IPRA.inst (Γ := Γ) all (push j u)
  simp only [SI,le,Fm.subst_eq,PTm.subst_monus,PTm.subst_zero,PTm.subst_succ,PTm.subst_num,subSum,count,Syn.subst_var] at out
  exact out

private theorem powerOne (p : PTm n) : Prf PRAAx Γ (power p one ≐ p) := by
  let g : PR 3 := binary mulR (.proj 1) (.proj 2)
  let f : PR 2 := .prec (numeral 1) g
  refine (PRA.comp f _ _).eqTrans <| Prf.eqTrans (congrApp f (us := pair one p) ?_) ?_
  · intro i; rcases (show i=0 ∨ i=1 by omega) with e|e <;> subst i <;> exact PRA.proj _ _
  · exact (PRA.precSucc _ _ zero (fun _ => p)).eqTrans <| (PRA.comp mulR _ _).eqTrans <|
      (mulRead _).eqTrans <| (congrMul ((PRA.proj 1 _).eqTrans <| (PRA.precZero _ _ _).eqTrans (numRead 1 _)) (PRA.proj 2 _)).eqTrans (one_mul _)
private theorem callThree (f : PR 3) {a b c : E ctx} {A B C : PTm n}
    (ha : reads (Γ := Γ) a x A) (hb : reads (Γ := Γ) b x B) (hc : reads (Γ := Γ) c x C) :
    reads (Γ := Γ) (call f [a,b,c]) x (app f (three A B C)) := by
  refine (PRA.comp f _ _).eqTrans (congrApp f ?_); intro i
  rcases ((by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i) with h|h|h <;> subst i <;> assumption

private theorem factorPositive (s h k : PTm n) : Prf PRAAx Γ (le one (app factorSum (env4 (p s) k (succ h) (succ s)))) := by
  let env := env4 (p s) k (succ h) (succ s)
  let x := push zero env
  have e1 (z : Env ["a","t","p","k","d","w"].length n) (atZero : Prf PRAAx Γ (z 1 ≐ zero)) :
      reads (Γ := Γ) (v "t"+1 : E ["a","t","p","k","d","w"]) z one :=
    (exprAdd ((PRA.proj 1 _).eqTrans atZero) (numRead 1 _)).eqTrans (zero_add _)
  let rowEnv := push (succ s) x
  have ir := (callThree irred (PRA.proj 2 _ : reads (v "p" : E ["a","t","p","k","d","w"]) rowEnv _) (e1 rowEnv (.eqRefl _))
    (PRA.proj 0 _ : reads (v "a" : E ["a","t","p","k","d","w"]) rowEnv _)).eqTrans (irredOne _ _)
  have row : Prf PRAAx Γ (terms fullBody rowEnv ≐ one) := by
    apply Prf.eqTrans _ (one_mul one)
    exact exprMul ir ((callFive _ (PRA.proj 2 _) (e1 rowEnv (.eqRefl _)) (PRA.proj 0 _) (PRA.proj 4 _) (PRA.proj 5 _)).eqTrans (dividesCyclo s h))
  have t : reads (Γ := Γ) (v "t"+1 : E ["t","p","k","d","w"]) x one :=
    (exprAdd (PRA.proj 0 _) (numRead 1 _)).eqTrans (zero_add _)
  have head := (sumRead "a" _ fullBody x (p s) ((call2 powR (PRA.proj 1 _ : reads (v "p" : E ["t","p","k","d","w"]) x _) t).eqTrans (powerOne _))).eqTrans
    ((sumNext _ _ _).eqTrans (congrAdd (.eqRefl _) row))
  have mod1 := (divideWitness (Γ := Γ) k zero k zero
    (((mul_comm _ _).eqTrans (one_mul _)).eqSymm.eqTrans (add_zero _).eqSymm) (le_refl _)).andE₂
  have mask : reads (Γ := Γ) (eqB (modE (v "k") (v "t"+1)) 0 : E ["t","p","k","d","w"]) x one :=
    equalZeros ((remainderRead (PRA.proj 2 _) t).eqTrans mod1) (numRead 0 _)
  have line : Prf PRAAx Γ (terms layer x ≐ sumPrefix (program _ fullBody) (succ s) x + one) :=
    (exprMul ((exprMul mask t).eqTrans (one_mul _)) head).eqTrans (one_mul _)
  have prefixEq := (sumNext (Γ := Γ) (program _ layer) zero env).eqTrans ((congrAdd (sumZero _ _) line).eqTrans (zero_add _))
  exact le_congr (.eqRefl _) (factorRead _).eqSymm (le_trans (le_congr (.eqRefl _) prefixEq.eqSymm (le_add_left _ _)) (firstLe _ _ _))

/-- Every prime-power exponent of every X^m-1 packet is positive. -/
theorem positiveCycloAll (s h k : PTm n) : Prf PRAAx Γ
    (le one (app rootDegree (six (succ h) zero zero one (p s) k))) := by
  let env := six (succ h) zero zero one (p s) k
  have test : reads (Γ := Γ) (leB 2 (v "p") : E ["d","H","u","v","p","k"]) env one :=
    topLe (numRead 2 _) (PRA.proj 4 _) ((succ_monus_succ _ _).eqTrans ((succ_monus_succ _ _).eqTrans (zero_le _)))
  refine .orE (zero_or_succ k) ?_ ?_
  · have eq : Prf PRAAx ((k ≐ zero)::Γ) (app rootDegree env ≐ succ h) :=
      iteS test.wk (iteS (u := zero) (equalZeros ((PRA.proj 5 _).eqTrans Prf.hyp0) (numRead 0 _)) (PRA.proj 0 _))
    exact le_congr (.eqRefl _) eq.eqSymm ((succ_monus_succ _ _).eqTrans (zero_le _))
  · let Δ := (k ≐ succ (pred k)) :: Γ
    have word : reads (ctx := ["d","H","u","v","p","k"]) (Γ := Δ)
        (call residueWord [v "d",v "H",v "u",v "v",v "p"]) env (succ s) :=
      (callFive _ (PRA.proj 0 _) (PRA.proj 1 _) (PRA.proj 2 _) (PRA.proj 3 _) (PRA.proj 4 _)).eqTrans (residueCyclo h s)
    have eq : Prf PRAAx Δ (app rootDegree env ≐ app factorSum (env4 (p s) k (succ h) (succ s))) := by
      apply iteS test.wk
      apply iteZ (unequalSZ (u := pred k) ((PRA.proj 5 env).eqTrans (show Prf PRAAx Δ (k ≐ succ (pred k)) from Prf.hyp0)) (numRead 0 _))
      refine (PRA.comp factorSum _ _).eqTrans (congrApp factorSum ?_)
      intro i; rcases ((by decide : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3) i) with hh|hh|hh|hh <;> subst i <;> first | exact word | exact PRA.proj _ _
    exact le_congr (.eqRefl _) eq.eqSymm (factorPositive s h k)

#print axioms positiveCycloAll
#print axioms someWitness
#print axioms dividesCyclo
#print axioms positiveCycloFirst
end GRHPort.FactorWitness
