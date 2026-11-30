import Kronecker
import PackRows
import PolynomialMasks

namespace GRHPort.PacketKronecker
open_ipra exports
open LeanProofs.IPRA.Common LeanProofs.IPRA.Division
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open GRHPort.Scan GRHPort.Horner GRHPort.RadixWords GRHPort.PackRows GRHPort.StockFermat
open GRHPort.PolynomialMasks
open GRHPort.Kronecker
set_option maxRecDepth 28000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
variable {n : Nat} {Γ : List (Fm PTm n)}
private abbrev pOf (t : PTm n) := succ (succ t)

private theorem subC {m : Nat} (σ : Fin n → PTm m) (p e a j : PTm n) :
    Syn.subst σ (C p e a j) = C (Syn.subst σ p) (Syn.subst σ e) (Syn.subst σ a) (Syn.subst σ j) := by
  change app _ _ = app _ _; congr 1; funext i; fin_cases i <;> rfl

private theorem coefficientSmall (t e a i : PTm n) : Γ ⊢[PRAAx] lt (C (pOf t) e a i) (pOf t) := by
  let p := pOf t
  refine .orE (lt_or_le i e) ?_ ?_
  · exact lt_congr (coefficientDigit (succ t) i e a Prf.hyp0).eqSymm (.eqRefl _) (div_mod _ (succ t)).andE₂
  · refine .orE (lt_or_eq_of_le (Prf.hyp0 : le e i::Γ ⊢[PRAAx] le e i)) ?_ ?_
    · exact lt_congr (coefficientAbove _ _ _ _ Prf.hyp0).eqSymm (.eqRefl _) (Order.zero_lt_of_eq_succ (.eqRefl p))
    · have eq : ((e ≐ i)::le e i::Γ) ⊢[PRAAx] C p e a i ≐ C p e a e := by
        apply congrApp; intro z; fin_cases z <;> first | exact Prf.hyp0.eqSymm | exact .eqRefl _
      exact lt_congr (eq.eqTrans (coefficientLeading _ _ _)).eqSymm (.eqRefl _) (succ_le_succ (succ_le_succ (zero_le _)))

private abbrev row : PTm 2 :=
  C (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)
def promote (p e a B K : PTm n) := pack row K (pairT p (pairT e a)) B
ipra_subst promote

private theorem getRow (i p e a : PTm n) : Γ ⊢[PRAAx] inst2 row i (pairT p (pairT e a)) ≐ C p e a i := by
  simp only [row,inst2,subC,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons]
  have z := snd_pair (Γ:=Γ) p (pairT e a)
  apply congrApp; intro k; fin_cases k
  · exact fst_pair _ _
  · exact (congrFst z).eqTrans (fst_pair _ _)
  · exact (congrSnd z).eqTrans (snd_pair _ _)
  · exact .eqRefl _

theorem promoteDigit {i K t s e a : PTm n}
    (inside : Γ ⊢[PRAAx] lt i K) (width : Γ ⊢[PRAAx] le (pOf t) (succ s)) :
    Γ ⊢[PRAAx] dig (promote (pOf t) e a (succ s) K) (succ s) i ≐ C (pOf t) e a i := by
  let p := pOf t; let B := succ s
  exact (coefficientDigit s i K _ inside).eqSymm.eqTrans <|
    (readCoefficient row K i (pairT p (pairT e a)) s inside).eqTrans <|
    (congrAp2 remF (getRow _ _ _ _) (.eqRefl _)).eqTrans
      (div_mod_of_lt (.eqRefl B) (lt_of_lt_of_le (coefficientSmall t e a i) width)).andE₂

private theorem capPromote {N K t s e a : PTm n}
    (range : Γ ⊢[PRAAx] le N K) (width : Γ ⊢[PRAAx] le (pOf t) (succ s)) :
    Γ ⊢[PRAAx] excess (promote (pOf t) e a (succ s) K) (succ s) N (pOf t) ≐ zero := by
  apply ceilingOfDigits; apply Prf.allI; apply Prf.impI
  let Δ := lt (var 0) (Syn.shift N)::Γ.map Fm.shift
  have ik : Δ ⊢[PRAAx] lt (var 0) (Syn.shift K) := lt_of_lt_of_le Prf.hyp0 (Order.shift_le range).wk
  have bw : Δ ⊢[PRAAx] le (pOf (Syn.shift t)) (succ (Syn.shift s)) := by
    simpa [pOf,Syn.shift] using (Order.shift_le width).wk
  have val := promoteDigit (e:=Syn.shift e) (a:=Syn.shift a) ik bw
  have bnd := le_congr val.eqSymm (.eqRefl _) (le_of_lt (coefficientSmall _ _ _ _))
  simpa [Δ,pOf,Syn.shift] using bnd

/- The following three local read rules expand the same compiled row and sum as
   part VIII, MonicProduct.lean. The destination accumulator here is wide-base
   ordinary multiplication. -/
private abbrev env (j p e a h b w : PTm n) := push j (six p e a h b w)
private abbrev pre (k j p e a h b w : PTm n) := sumPrefix (program _ summand) k (env j p e a h b w)
private theorem preSub {m : Nat} (σ : Fin n → PTm m) (k j p e a h b w : PTm n) :
    Syn.subst σ (pre k j p e a h b w) = pre (Syn.subst σ k) (Syn.subst σ j) (Syn.subst σ p)
      (Syn.subst σ e) (Syn.subst σ a) (Syn.subst σ h) (Syn.subst σ b) (Syn.subst σ w) := by
  change app _ _ = app _ _; congr 1; funext i; fin_cases i <;> rfl
private theorem readC {ctx : List String} {x : Env ctx.length n} {l r s t : E ctx} {L R S T : PTm n}
    (hl : reads (Γ:=Γ) l x L) (hr : reads (Γ:=Γ) r x R) (hs : reads (Γ:=Γ) s x S) (ht : reads (Γ:=Γ) t x T) :
    reads (Γ:=Γ) (call monicAt [l,r,s,t]) x (C L R S T) := by
  refine (PRA.comp _ _ _).eqTrans (congrApp _ ?_); intro i; fin_cases i <;> assumption
private theorem nextTerm (i j p e a h b w : PTm n) : Γ ⊢[PRAAx]
    terms summand (push i (env j p e a h b w)) ≐ C p e a i * C p h b (monus j i) :=
  exprMul (readC (PRA.proj 2 _) (PRA.proj 3 _) (PRA.proj 4 _) (PRA.proj 0 _))
    (readC (PRA.proj 2 _) (PRA.proj 5 _) (PRA.proj 6 _) (exprSub (PRA.proj 1 _) (PRA.proj 0 _)))
private theorem full (j p e a h b w : PTm n) : Γ ⊢[PRAAx] conv j p e a h b w ≐ pre (succ j) j p e a h b w :=
  sumRead "i" _ _ _ _ ((exprAdd (PRA.proj 0 _) (numRead 1 _)).eqTrans (succ_eq_add_one _).eqSymm)

private theorem prefixStep {i j t s e a h b w K : PTm n} (inside : Γ ⊢[PRAAx] lt j K)
    (idx : Γ ⊢[PRAAx] lt i (succ j)) (width : Γ ⊢[PRAAx] le (pOf t) (succ s)) :
    let X := promote (pOf t) e a (succ s) K; let Y := promote (pOf t) h b (succ s) K
    (Γ ⊢[PRAAx] convolution X Y (succ s) j i ≐ pre i j (pOf t) e a h b w) →
    (Γ ⊢[PRAAx] convolution X Y (succ s) j (succ i) ≐ pre (succ i) j (pOf t) e a h b w) := by
  intro X Y ih
  have ik := lt_of_le_of_lt (le_of_lt_succ idx) inside
  have dk := lt_of_le_of_lt (monus_le_self j i) inside
  have cols := congrMul (promoteDigit (e:=e) (a:=a) ik width) (promoteDigit (e:=h) (a:=b) dk width)
  exact (rowStep _ _ _ _ _).eqTrans ((congrAdd ih (cols.eqTrans (nextTerm _ _ _ _ _ _ _ _).eqSymm)).eqTrans (sumNext _ _ _).eqSymm)

private theorem prefixAgree {j t s e a h b w K : PTm n} (inside : Γ ⊢[PRAAx] lt j K)
    (width : Γ ⊢[PRAAx] le (pOf t) (succ s)) :
    let X := promote (pOf t) e a (succ s) K; let Y := promote (pOf t) h b (succ s) K
    Γ ⊢[PRAAx] convolution X Y (succ s) j (succ j) ≐ conv j (pOf t) e a h b w := by
  intro X Y
  let P : Fm PTm (n+1) := convolution (Syn.shift X) (Syn.shift Y) (succ (Syn.shift s)) (Syn.shift j) (var 0) ≐
    pre (var 0) (Syn.shift j) (pOf (Syn.shift t)) (Syn.shift e) (Syn.shift a) (Syn.shift h) (Syn.shift b) (Syn.shift w)
  have result : Γ ⊢[PRAAx] P.subst (Syn.inst (succ j)) := by
    apply qfIndUpTo (succ j) (P:=P) trivial
    · simp only [P,Fm.subst_eq,subst_convolution,preSub,pOf,PTm.subst_succ,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact (sum_zero _ _).eqTrans (sumZero _ _).eqSymm
    · simp only [P,Fm.subst_eq,subst_convolution,preSub,pOf,PTm.subst_succ,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      apply Prf.impI
      let Δ := lt (var 0) (Syn.shift (succ j))::P::Γ.map Fm.shift
      have bound : Δ ⊢[PRAAx] lt (var 0) (succ (Syn.shift j)) := by simpa [Δ,Syn.shift] using (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (succ j)))
      have bw : Δ ⊢[PRAAx] le (pOf (Syn.shift t)) (succ (Syn.shift s)) := by simpa [pOf,Syn.shift] using (Order.shift_le width).wk.wk
      have prev : Δ ⊢[PRAAx] P := Prf.hyp1
      simp only [P,X,Y,Syn.shift,subst_promote,pOf,PTm.subst_succ] at prev
      have out := prefixStep (i:=var 0) (Order.shift_lt inside).wk.wk bound bw prev
      simpa [Δ,P,X,Y,pOf,Syn.shift] using out
  apply Prf.eqTrans _ (full _ _ _ _ _ _ _).eqSymm
  simpa only [P,Fm.subst_eq,subst_convolution,preSub,pOf,PTm.subst_succ,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using result

/-- Relate the literal packet product's unreduced convolution to a digit of one
    integer product of the widened monic inputs. Includes their leading ones. -/
theorem literalProduct {j t s e a h b w K : PTm n} (inside : Γ ⊢[PRAAx] lt j K)
    (width : Γ ⊢[PRAAx] le (pOf t) (succ s))
    (space : Γ ⊢[PRAAx] lt (succ j*pOf t*pOf t) (succ s)) :
    Γ ⊢[PRAAx] dig (promote (pOf t) e a (succ s) K*promote (pOf t) h b (succ s) K) (succ s) j ≐
      conv j (pOf t) e a h b w :=
  (wideProductColumn (capPromote inside width) (capPromote inside width) space).eqTrans (prefixAgree inside width)

/-- A successful literal product mask supplies the exact congruence on widened words. -/
theorem acceptedColumn {j t s e a h b w K : PTm n} (inside : Γ ⊢[PRAAx] lt j K)
    (width : Γ ⊢[PRAAx] le (pOf t) (succ s)) (space : Γ ⊢[PRAAx] lt (succ j*pOf t*pOf t) (succ s))
    (deg : Γ ⊢[PRAAx] le j (e+h)) (ok : Γ ⊢[PRAAx] app productEquals (six (pOf t) e a h b w) ≐ one) :
    Γ ⊢[PRAAx] rem (dig (promote (pOf t) e a (succ s) K*promote (pOf t) h b (succ s) K) (succ s) j) (pOf t) ≐
      C (pOf t) (e+h) w j :=
  (congrAp2 remF (literalProduct (w:=w) inside width space) (.eqRefl _)).eqTrans
    ((remaindersAgree _ (succ t)).eqSymm.eqTrans (PolynomialMasks.productColumn _ _ _ _ _ _ _ deg ok))


/-- Pack the lower d coefficients of a wide word back in the packet base.
    The implicit leading one and specified degree d are supplied by the caller. -/
private abbrev cutRow : PTm 2 := dig (fstT (var 1)) (sndT (var 1)) (var 0)
def narrow (x B p d : PTm n) := pack cutRow d (pairT x B) p

theorem narrowCoefficient {x B t d i : PTm n} (bound : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] C (succ t) d (narrow x B (succ t) d) i ≐ rem (dig x B i) (succ t) := by
  refine (readCoefficient cutRow d i (pairT x B) t bound).eqTrans (congrAp2 remF ?_ (.eqRefl _))
  simp only [cutRow,inst2,subst_dig,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.head_cons]
  exact congrAp2 remF (congrAp2 quoF (fst_pair _ _) (congrAp2 powF (.eqRefl _) (snd_pair _ _))) (snd_pair _ _)

theorem narrowBound (x B t d : PTm n) : Γ ⊢[PRAAx] lt (narrow x B (succ t) d) (power (succ t) d) :=
  lt_congr (.eqRefl _) (powersAgree _ _).eqSymm (PackRows.wordBound _ _ _ _)

private theorem backColumn {j t s e a h b w K : PTm n} (inside : Γ ⊢[PRAAx] lt j K)
    (width : Γ ⊢[PRAAx] le (pOf t) (succ s)) (space : Γ ⊢[PRAAx] lt (succ j*pOf t*pOf t) (succ s))
    (rowOk : Γ ⊢[PRAAx] rem (dig (promote (pOf t) e a (succ s) K*promote (pOf t) h b (succ s) K) (succ s) j) (pOf t) ≐
      C (pOf t) (e+h) w j) : Γ ⊢[PRAAx] column j (pOf t) e a h b w :=
  (remaindersAgree _ (succ t)).eqTrans ((congrAp2 remF (literalProduct (w:=w) inside width space).eqSymm (.eqRefl _)).eqTrans rowOk)

def allWide (t s e a h b w K : PTm n) : Fm PTm n :=
  let X := promote (pOf t) e a (succ s) K; let Y := promote (pOf t) h b (succ s) K
  Fm.all (le (var 0) (Syn.shift e+Syn.shift h) ⟶
    (rem (dig (Syn.shift X*Syn.shift Y) (succ (Syn.shift s)) (var 0)) (pOf (Syn.shift t)) ≐
      C (pOf (Syn.shift t)) (Syn.shift e+Syn.shift h) (Syn.shift w) (var 0)))

theorem productOfWide {t s e a h b w K : PTm n}
    (width : Γ ⊢[PRAAx] le (pOf t) (succ s)) (ends : Γ ⊢[PRAAx] lt (e+h) K)
    (space : Γ ⊢[PRAAx] lt (succ (e+h)*pOf t*pOf t) (succ s)) (rows : Γ ⊢[PRAAx] allWide t s e a h b w K) :
    Γ ⊢[PRAAx] app productEquals (six (pOf t) e a h b w) ≐ one := by
  apply PolynomialMasks.productIntro; apply Prf.impI
  let J : PTm (n+1) := var 0
  let D := Syn.shift e+Syn.shift h
  let Δ := le J D::Γ.map Fm.shift
  have jle : Δ ⊢[PRAAx] le J D := Prf.hyp0
  have bw : Δ ⊢[PRAAx] le (pOf (Syn.shift t)) (succ (Syn.shift s)) := by
    simpa [pOf,Syn.shift] using (Order.shift_le width).wk
  have dk : Δ ⊢[PRAAx] lt D (Syn.shift K) := by simpa [D,Syn.shift] using (Order.shift_lt ends).wk
  have fullB : Δ ⊢[PRAAx] lt (succ D*pOf (Syn.shift t)*pOf (Syn.shift t)) (succ (Syn.shift s)) := by
    simpa [D,pOf,Syn.shift] using (Order.shift_lt space).wk
  have limited := lt_of_le_of_lt (mul_le_mul_right _ (mul_le_mul_right _ (succ_le_succ jle))) fullB
  have raw := Prf.impE rows.allOpen.wk jle
  simp only [allWide,Syn.shift,subst_promote,pOf,PTm.subst_succ] at raw
  have out := backColumn (lt_of_le_of_lt jle dk) bw limited raw
  simpa [Δ,D,J,pOf,Syn.shift] using out
#print axioms narrowCoefficient
#print axioms narrowBound
#print axioms productOfWide


/-- Start directly from a positive value of the literal divisor mask. -/
theorem markedColumn {j t s e a d w K : PTm n} (inside : Γ ⊢[PRAAx] lt j K)
    (width : Γ ⊢[PRAAx] le (pOf t) (succ s)) (space : Γ ⊢[PRAAx] lt (succ j*pOf t*pOf t) (succ s))
    (jd : Γ ⊢[PRAAx] le j d) (hit : Γ ⊢[PRAAx] app divides (five (pOf t) e a d w) ≐ one) :
    let q := quotientWord (pOf t) e a d w
    Γ ⊢[PRAAx] rem (dig (promote (pOf t) e a (succ s) K * promote (pOf t) (monus d e) q (succ s) K)
      (succ s) j) (pOf t) ≐ C (pOf t) d w j := by
  intro q
  have ev := divideElim _ _ _ _ _ hit
  have deg := eq_add_of_le ev.andE₁
  refine (acceptedColumn inside width space (le_congr (.eqRefl _) deg jd) ev.andE₂.andE₂).eqTrans ?_
  apply congrApp; intro j; fin_cases j <;> first | exact deg.eqSymm | exact .eqRefl _

/-- The reverse bridge proves the packet's divisor bit when the prescribed
    cofactor has the supplied degree and its widened product rows hold. -/
theorem dividesOfWide {t s e a d w K q : PTm n}
    (width : Γ ⊢[PRAAx] le (pOf t) (succ s)) (de : Γ ⊢[PRAAx] le e d)
    (ends : Γ ⊢[PRAAx] lt (e+monus d e) K)
    (space : Γ ⊢[PRAAx] lt (succ (e+monus d e)*pOf t*pOf t) (succ s))
    (qSize : Γ ⊢[PRAAx] lt q (power (pOf t) (monus d e)))
    (rows : Γ ⊢[PRAAx] allWide t s e a (monus d e) q w K) :
    Γ ⊢[PRAAx] app divides (five (pOf t) e a d w) ≐ one :=
  divideIntro _ _ _ _ _ _ de qSize (productOfWide width ends space rows)
#print axioms markedColumn
#print axioms dividesOfWide

#print axioms promoteDigit
#print axioms literalProduct
#print axioms acceptedColumn
end GRHPort.PacketKronecker
