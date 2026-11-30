import BoolElim
import Horner
import IPRADerivations.Core.BoundedSums

namespace GRHPort.PolynomialMasks
open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open GRHPort.Scan GRHPort.Division GRHPort.Horner GRHPort.BoolElim

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {n k : Nat} {Γ : List (Fm PTm n)} {ctx : List String} {x : Env ctx.length n}

private theorem readCall4 (f : PR 4) {a b c d : E ctx} {A B C D : PTm n}
    (ha : reads (Γ := Γ) a x A) (hb : reads (Γ := Γ) b x B)
    (hc : reads (Γ := Γ) c x C) (hd : reads (Γ := Γ) d x D) :
    reads (Γ := Γ) (call f [a,b,c,d]) x (app f (env4 A B C D)) := by
  refine (PRA.comp f _ _).eqTrans (congrApp f ?_)
  intro i; fin_cases i <;> assumption

private theorem readEquality {a b : E ctx} {A B : PTm n}
    (ha : reads (Γ := Γ) a x A) (hb : reads (Γ := Γ) b x B)
    (hit : Prf PRAAx Γ (app clipR (fun _ => terms (eqB a b) x) ≐ one)) :
    Prf PRAAx Γ (A ≐ B) := by
  apply LeanProofs.IPRA.le_antisymm
  · refine .orE (zero_or_succ (monus A B)) Prf.hyp0 ?_
    have bad := (exprMul (failLe ha.wk hb.wk (show Prf PRAAx ((monus A B ≐ succ (pred (monus A B)))::Γ) _ from Prf.hyp0))
      (Prf.eqRefl (terms (leB b a) x))).eqTrans (zero_mul _)
    exact succ_ne_zero' _ (hit.wk.eqSymm.eqTrans ((congrApp clipR (fun _ => bad)).eqTrans clipZero))
  · refine .orE (zero_or_succ (monus B A)) Prf.hyp0 ?_
    have bad := (exprMul (Prf.eqRefl (terms (leB a b) x))
      (failLe hb.wk ha.wk (show Prf PRAAx ((monus B A ≐ succ (pred (monus B A)))::Γ) _ from Prf.hyp0))).eqTrans (mul_zero _)
    exact succ_ne_zero' _ (hit.wk.eqSymm.eqTrans ((congrApp clipR (fun _ => bad)).eqTrans clipZero))

private theorem guardSplit {a b body : E ctx} {A B : PTm n}
    (ha : reads (Γ := Γ) a x A) (hb : reads (Γ := Γ) b x B)
    (yes : reads (Γ := Γ) (leB a b * body) x one) :
    Prf PRAAx Γ (le A B ⋏ (terms body x ≐ one)) := by
  have g : Prf PRAAx Γ (le A B) := by
    refine .orE (zero_or_succ (monus A B)) Prf.hyp0 ?_
    have neg := (exprMul (failLe ha.wk hb.wk (show Prf PRAAx ((monus A B ≐ succ (pred (monus A B)))::Γ) _ from Prf.hyp0))
      (Prf.eqRefl (terms body x))).eqTrans (zero_mul _)
    exact succ_ne_zero' _ (yes.wk.eqSymm.eqTrans neg)
  exact .andI g (((exprMul (topLe ha hb g) (Prf.eqRefl (terms body x))).eqTrans (one_mul _)).eqSymm.eqTrans yes)

abbrev convE : E ("j"::pc) := sumTo "i" (v "j"+1) summand
abbrev targetE : E ("j"::pc) := call monicAt [v "p",v "e"+v "h",v "w",v "j"]
abbrev rowE : E ("j"::pc) := eqB (modE convE (v "p")) targetE
abbrev conv (j p e a h b w : PTm n) := terms convE (push j (six p e a h b w))
abbrev column (j p e a h b w : PTm n) : Fm PTm n :=
  R (conv j p e a h b w) p ≐ C p (e+h) w j

private theorem productRead (p e a h b w : PTm n) : Prf PRAAx Γ
    (app productEquals (six p e a h b w) ≐ allPre (program _ rowE) (succ (e+h)) (six p e a h b w)) :=
  ofBound (allProgram (program _ rowE)) _ _ _
    ((exprAdd (exprAdd (PRA.proj 1 _) (PRA.proj 3 _)) (numRead 1 _)).eqTrans (succ_eq_add_one _).eqSymm)

private theorem targetRead (j p e a h b w : PTm n) :
    reads (Γ := Γ) targetE (push j (six p e a h b w)) (C p (e+h) w j) :=
  readCall4 _ (PRA.proj 1 _) (exprAdd (PRA.proj 2 _) (PRA.proj 4 _)) (PRA.proj 6 _) (PRA.proj 0 _)

/-- Every coefficient identity, including the top row, follows from the literal product mask. -/
theorem productColumn (p e a h b w j : PTm n) (bound : Prf PRAAx Γ (le j (e+h)))
    (ok : Prf PRAAx Γ (app productEquals (six p e a h b w) ≐ one)) :
    Prf PRAAx Γ (column j p e a h b w) := by
  have hit := allAcceptedRow (program _ rowE) j (succ (e+h)) (six p e a h b w)
    ((succ_monus_succ _ _).eqTrans bound) ((productRead _ _ _ _ _ _).eqSymm.eqTrans ok)
  exact readEquality (remainderRead (Prf.eqRefl (conv j p e a h b w)) (PRA.proj 1 _))
    (targetRead _ _ _ _ _ _ _) hit

abbrev divisCtx := ["p","e","a","d","w"]
abbrev candidate : E ("b"::divisCtx) := call productEquals
  [v "p", v "e", v "a", v "d"-v "e", v "b", v "w"]
abbrev quotientScan : E divisCtx := anyTo "b" (powE (v "p") (v "d"-v "e")) candidate
abbrev quotientWord (p e a d w : PTm n) :=
  lastAt (program _ candidate) (power p (monus d e)) (five p e a d w)

private theorem scanRead (p e a d w : PTm n) :
    reads (Γ := Γ) quotientScan (five p e a d w)
      (at' (anyP (program _ candidate)) (power p (monus d e)) (five p e a d w)) :=
  ofBound _ _ _ _ (call2 powR (PRA.proj 0 _) (exprSub (PRA.proj 3 _) (PRA.proj 1 _)))

private theorem candidateRead (b p e a d w : PTm n) : Prf PRAAx Γ
    (at' (program _ candidate) b (five p e a d w) ≐ app productEquals (six p e a (monus d e) b w)) := by
  refine (PRA.comp productEquals _ _).eqTrans (congrApp productEquals ?_)
  intro j; fin_cases j <;> first | exact PRA.proj _ _ | exact exprSub (PRA.proj 4 _) (PRA.proj 2 _)

/-- Bounded choice of a genuine monic quotient for arbitrary degrees and lower words. -/
theorem divideElim (p e a d w : PTm n)
    (ok : Prf PRAAx Γ (app divides (five p e a d w) ≐ one)) :
    Prf PRAAx Γ (le e d ⋏ (lt (quotientWord p e a d w) (power p (monus d e)) ⋏
      (app productEquals (six p e a (monus d e) (quotientWord p e a d w) w) ≐ one))) := by
  have parts := guardSplit (a := (v "e" : E divisCtx)) (b := v "d") (body := quotientScan)
    (PRA.proj 1 _) (PRA.proj 3 _) ok
  have chosen := anyAcceptedRow (program _ candidate) (power p (monus d e)) (five p e a d w)
    ((scanRead p e a d w).eqSymm.eqTrans parts.andE₂)
  have bit := (congrApp clipR (fun _ => (candidateRead (Γ := Γ) (quotientWord p e a d w) p e a d w).eqTrans
    (productRead _ _ _ _ _ _))).eqSymm.eqTrans chosen.andE₂
  exact .andI parts.andE₁ (.andI chosen.andE₁ ((productRead _ _ _ _ _ _).eqTrans (allIsBit _ _ _ bit)))

/-- In the reverse direction the caller may supply any successful quotient in range. -/
theorem divideIntro (p e a d w b : PTm n) (degree : Prf PRAAx Γ (le e d))
    (bound : Prf PRAAx Γ (lt b (power p (monus d e))))
    (ok : Prf PRAAx Γ (app productEquals (six p e a (monus d e) b w) ≐ one)) :
    Prf PRAAx Γ (app divides (five p e a d w) ≐ one) := by
  have row := (candidateRead b p e a d w).eqTrans ok
  have hit := GRHPort.FactorWitness.someWitness (program _ candidate) b (power p (monus d e))
    (five p e a d w) bound row
  exact (exprMul (topLe (PRA.proj 1 _) (PRA.proj 3 _) degree)
    ((scanRead _ _ _ _ _).eqTrans hit)).eqTrans (one_mul _)

abbrev irCtx := ["p","e","a"]
abbrev noDivisor : E ("b"::"t"::irCtx) :=
  eqB (call divides [v "p", v "t"+1, v "b", v "e", v "a"]) 0
abbrev allWords : E ("t"::irCtx) := allTo "b" (powE (v "p") (v "t"+1)) noDivisor
abbrev allDegrees : E irCtx := allTo "t" (v "e"-1) allWords

/-- The packet excludes every individual lower word at every positive proper degree. -/
theorem irreducibleExcludes (p e a t b : PTm n)
    (ok : Prf PRAAx Γ (app irred (three p e a) ≐ one))
    (degree : Prf PRAAx Γ (lt t (monus e one)))
    (word : Prf PRAAx Γ (lt b (power p (succ t)))) :
    Prf PRAAx Γ (app divides (five p (succ t) b e a) ≐ zero) := by
  let u := three p e a
  let v' := push t u
  have parts := guardSplit (a := (1 : E irCtx)) (b := v "e") (body := allDegrees)
    (numRead 1 _) (PRA.proj 1 _) ok
  have outer : reads (Γ := Γ) allDegrees u (allPre (program _ allWords) (monus e one) u) :=
    ofBound _ _ _ _ (exprSub (PRA.proj 1 _) (numRead 1 _))
  have inner : reads (Γ := Γ) allWords v' (allPre (program _ noDivisor) (power p (succ t)) v') :=
    ofBound _ _ _ _ (call2 powR (PRA.proj 1 _) ((exprAdd (PRA.proj 0 _) (numRead 1 _)).eqTrans (succ_eq_add_one _).eqSymm))
  have iclip := allAcceptedRow (program _ allWords) t (monus e one) u degree (outer.eqSymm.eqTrans parts.andE₂)
  have ifull := allIsBit (program _ noDivisor) (power p (succ t)) v'
    ((congrApp clipR (fun _ => inner)).eqSymm.eqTrans iclip)
  have row := allAcceptedRow (program _ noDivisor) b (power p (succ t)) v' word ifull
  apply readEquality _ (numRead 0 _) row
  refine (PRA.comp divides _ _).eqTrans (congrApp divides ?_)
  intro j; fin_cases j <;> first | exact PRA.proj _ _ | exact (exprAdd (PRA.proj 1 _) (numRead 1 _)).eqTrans (succ_eq_add_one _).eqSymm

private abbrev above (u : Env k n) : Env k (n+1) := fun i => Syn.shift (u i)
private theorem subAt {m : Nat} (σ : Fin n → PTm m) (f : PR (k+1)) (j : PTm n) (u : Env k n) :
    Syn.subst σ (at' f j u) = at' f (Syn.subst σ j) (fun r => Syn.subst σ (u r)) := by
  change app _ _ = app _ _; congr 1; funext r; exact Fin.cases rfl (fun _ => rfl) r

private theorem allSucc (f : PR (k+1)) (j : PTm n) (u : Env k n) :
    Prf PRAAx Γ (allPre f (succ j) u ≐ allPre f j u * app clipR (fun _ => at' f j u)) := by
  refine (PRA.precSucc _ _ j u).eqTrans <| (PRA.comp mulR _ _).eqTrans <| (mulRead _).eqTrans ?_
  exact congrMul (PRA.proj 1 _) ((PRA.comp clipR _ _).eqTrans (congrApp clipR (fun _ => stepRead _ _ _ _)))

/-- Assemble the Boolean all-scan from an in-range row rule, with a single QF induction. -/
theorem allIntro (f : PR (k+1)) (N : PTm n) (u : Env k n)
    (row : Prf PRAAx (Γ.map Fm.shift)
      (lt (var 0) (Syn.shift N) ⟶ (at' f (var 0) (above u) ≐ one))) :
    Prf PRAAx Γ (allPre f N u ≐ one) := by
  let P : Fm PTm (n+1) := at' (allProgram f) (var 0) (above u) ≐ one
  have out : Prf PRAAx Γ (P.subst (Syn.inst N)) := by
    apply qfIndUpTo N (P := P) trivial
    · simp only [P,Fm.subst_eq,subAt,above,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,LeanProofs.IPRA.one,PTm.subst_succ,PTm.subst_zero]
      exact (PRA.precZero _ _ _).eqTrans (numRead 1 _)
    · simp only [P,Fm.subst_eq,subAt,above,Syn.subst_var,Syn.repl_zero,subst_repl_shift,LeanProofs.IPRA.one,PTm.subst_succ,PTm.subst_zero]
      apply Prf.impI
      have hit := Prf.impE (Γ := lt (var 0) (Syn.shift N) :: P :: Γ.map Fm.shift) row.wk.wk Prf.hyp0
      exact (allSucc _ _ _).eqTrans ((congrMul Prf.hyp1 ((congrApp clipR (fun _ => hit)).eqTrans (clipS _))).eqTrans (one_mul _))
  simpa only [P,Fm.subst_eq,subAt,above,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,LeanProofs.IPRA.one,PTm.subst_succ,PTm.subst_zero] using out

private theorem equalBit {l r : E ctx} {t : PTm n} (hl : reads (Γ := Γ) l x t) (hr : reads (Γ := Γ) r x t) :
    reads (Γ := Γ) (eqB l r) x one :=
  (exprMul (topLe hl hr (le_refl _)) (topLe hr hl (le_refl _))).eqTrans (one_mul _)

/-- All coefficient equations imply the literal product test, at variable degrees. -/
theorem productIntro (p e a h b w : PTm n)
    (rows : Prf PRAAx (Γ.map Fm.shift)
      (le (var 0) (Syn.shift e + Syn.shift h) ⟶
       column (var 0) (Syn.shift p) (Syn.shift e) (Syn.shift a) (Syn.shift h) (Syn.shift b) (Syn.shift w))) :
    Prf PRAAx Γ (app productEquals (six p e a h b w) ≐ one) := by
  apply Prf.eqTrans (productRead _ _ _ _ _ _)
  apply allIntro
  apply Prf.impI
  have jle : Prf PRAAx (lt (var 0) (Syn.shift (succ (e+h))) :: Γ.map Fm.shift)
      (le (var 0) (Syn.shift e + Syn.shift h)) := by
    have hh : Syn.shift (succ (e+h)) = succ (Syn.shift e + Syn.shift h) := by simp [Syn.shift]
    rw [hh]; exact (succ_monus_succ _ _).eqSymm.eqTrans Prf.hyp0
  have col := Prf.impE rows.wk jle
  have bit := equalBit ((remainderRead (v := (v "p" : E ("j"::pc))) (u := convE) (Prf.eqRefl (conv (var 0) (Syn.shift p) (Syn.shift e)
    (Syn.shift a) (Syn.shift h) (Syn.shift b) (Syn.shift w))) (PRA.proj 1 _)).eqTrans col)
    (targetRead _ _ _ _ _ _ _)
  apply Prf.eqTrans _ bit
  apply congrApp
  intro j; fin_cases j <;> exact .eqRefl _

#print axioms allIntro
#print axioms productIntro

#print axioms productColumn
#print axioms divideElim
#print axioms divideIntro
#print axioms irreducibleExcludes
end GRHPort.PolynomialMasks
