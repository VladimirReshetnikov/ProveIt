import PackRows
import PolynomialMasks
import PacketIntersection

namespace GRHPort.MonicProduct
open_ipra exports
open LeanProofs.IPRA.Common LeanProofs.IPRA.Division
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open GRHPort.Scan GRHPort.Division GRHPort.Horner GRHPort.PolynomialMasks
open GRHPort.RadixWords GRHPort.PackRows GRHPort.StockFermat GRHPort.VariableWord

set_option maxRecDepth 28000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
variable {n : Nat} {Γ : List (Fm PTm n)}

private abbrev env (j p e a h b w : PTm n) := push j (six p e a h b w)
private abbrev pre (k j p e a h b w : PTm n) :=
  sumPrefix (program _ summand) k (env j p e a h b w)
private theorem preSub {m : Nat} (σ : Fin n → PTm m) (k j p e a h b w : PTm n) :
    Syn.subst σ (pre k j p e a h b w) = pre (Syn.subst σ k) (Syn.subst σ j)
      (Syn.subst σ p) (Syn.subst σ e) (Syn.subst σ a) (Syn.subst σ h)
      (Syn.subst σ b) (Syn.subst σ w) := by
  change app _ _ = app _ _; congr 1; funext i; fin_cases i <;> rfl

private theorem readC {ctx : List String} {x : Env ctx.length n}
    {l r s t : E ctx} {L R S T : PTm n}
    (hl : reads (Γ := Γ) l x L) (hr : reads (Γ := Γ) r x R)
    (hs : reads (Γ := Γ) s x S) (ht : reads (Γ := Γ) t x T) :
    reads (Γ := Γ) (call monicAt [l,r,s,t]) x (C L R S T) := by
  refine (PRA.comp _ _ _).eqTrans (congrApp _ ?_); intro i; fin_cases i <;> assumption

private theorem readRow (i j p e a h b w : PTm n) :
    Γ ⊢[PRAAx] terms summand (push i (env j p e a h b w)) ≐
      C p e a i * C p h b (monus j i) :=
  exprMul (readC (PRA.proj 2 _) (PRA.proj 3 _) (PRA.proj 4 _) (PRA.proj 0 _))
    (readC (PRA.proj 2 _) (PRA.proj 5 _) (PRA.proj 6 _) (exprSub (PRA.proj 1 _) (PRA.proj 0 _)))

private theorem full (j p e a h b w : PTm n) :
    Γ ⊢[PRAAx] conv j p e a h b w ≐ pre (succ j) j p e a h b w :=
  sumRead "i" _ _ _ _ ((exprAdd (PRA.proj 0 _) (numRead 1 _)).eqTrans (succ_eq_add_one _).eqSymm)

/-- The target word is a syntactic parameter of the compiled convolution, but does not
affect its value. The proof reads every term of the actual bounded sum. -/
theorem independent (j p e a h b w v : PTm n) : Γ ⊢[PRAAx] conv j p e a h b w ≐ conv j p e a h b v := by
  refine (full _ _ _ _ _ _ _).eqTrans (Prf.eqTrans ?_ (full _ _ _ _ _ _ _).eqSymm)
  apply GRHPort.PacketIntersection.prefixCongr
  have row := (readRow (Γ := Γ.map Fm.shift) (var 0) (Syn.shift j) (Syn.shift p) (Syn.shift e)
    (Syn.shift a) (Syn.shift h) (Syn.shift b) (Syn.shift w)).eqTrans
    (readRow _ _ _ _ _ _ _ (Syn.shift v)).eqSymm
  refine Prf.eqTrans ?_ (row.eqTrans ?_) <;> apply congrApp <;> intro i <;> fin_cases i <;> exact .eqRefl _

private theorem early (i p e a h b w : PTm n) (ij : Γ ⊢[PRAAx] lt i e) :
    Γ ⊢[PRAAx] terms summand (push i (env (e+h) p e a h b w)) ≐ zero := by
  let d := monus e (succ i)
  have shape : Γ ⊢[PRAAx] e+h ≐ i+(succ h+d) := by
    refine (congrAdd (eq_add_of_le ij) (.eqRefl _)).eqTrans ?_
    have assoc (I D H : PTm n) : Γ ⊢[PRAAx] (succ I+D)+H ≐ I+(succ H+D) := by
      apply deriveNat; ipra_simps; ring
    exact assoc i d h
  have large : Γ ⊢[PRAAx] lt h (monus (e+h) i) :=
    le_congr (.eqRefl _) (monus_of_eq shape).eqSymm (le_add_right _ _)
  exact (readRow _ _ _ _ _ _ _ _).eqTrans <|
    (congrMul (.eqRefl _) (coefficientAbove _ _ _ _ large)).eqTrans (mul_zero _)

private theorem center (p e a h b w : PTm n) :
    Γ ⊢[PRAAx] terms summand (push e (env (e+h) p e a h b w)) ≐ one := by
  have sec : Γ ⊢[PRAAx] C p h b (monus (e+h) e) ≐ C p h b h := by
    apply congrApp; intro i; fin_cases i <;> first | exact .eqRefl _ | exact add_monus' _ _
  exact (readRow _ _ _ _ _ _ _ _).eqTrans <| (congrMul (coefficientLeading _ _ _)
    (sec.eqTrans (coefficientLeading _ _ _))).eqTrans (one_mul _)

private theorem late (i j p e a h b w : PTm n) (ltI : Γ ⊢[PRAAx] lt e i) :
    Γ ⊢[PRAAx] terms summand (push i (env j p e a h b w)) ≐ zero :=
  (readRow _ _ _ _ _ _ _ _).eqTrans ((congrMul (coefficientAbove _ _ _ _ ltI) (.eqRefl _)).eqTrans (zero_mul _))

private theorem start (p e a h b w : PTm n) :
    Γ ⊢[PRAAx] pre e (e+h) p e a h b w ≐ zero := by
  let F : Fm PTm (n+1) := pre (var 0) (Syn.shift e + Syn.shift h) (Syn.shift p)
    (Syn.shift e) (Syn.shift a) (Syn.shift h) (Syn.shift b) (Syn.shift w) ≐ zero
  have out : Γ ⊢[PRAAx] F.subst (Syn.inst e) := by
    apply qfIndUpTo e (P := F) trivial
    · simp only [F,Fm.subst_eq,preSub,PTm.subst_add,PTm.subst_zero,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact sumZero _ _
    · simp only [F,Fm.subst_eq,preSub,PTm.subst_add,PTm.subst_zero,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      apply Prf.impI
      exact (sumNext _ _ _).eqTrans ((congrAdd Prf.hyp1 (early _ _ _ _ _ _ _ Prf.hyp0)).eqTrans (zero_add _))
  simpa only [F,Fm.subst_eq,preSub,PTm.subst_add,PTm.subst_zero,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using out

private theorem after (t j p e a h b w : PTm n) :
    Γ ⊢[PRAAx] pre (succ e+t) j p e a h b w ≐ pre (succ e) j p e a h b w := by
  let F : Fm PTm (n+1) := pre (succ (Syn.shift e)+var 0) (Syn.shift j) (Syn.shift p)
    (Syn.shift e) (Syn.shift a) (Syn.shift h) (Syn.shift b) (Syn.shift w) ≐
    pre (succ (Syn.shift e)) (Syn.shift j) (Syn.shift p) (Syn.shift e) (Syn.shift a)
      (Syn.shift h) (Syn.shift b) (Syn.shift w)
  have out : Γ ⊢[PRAAx] F.subst (Syn.inst t) := by
    apply qfIndUpTo t (P := F) trivial
    · simp only [F,Fm.subst_eq,preSub,PTm.subst_add,PTm.subst_succ,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      apply congrApp; intro i; fin_cases i <;> first | exact add_zero _ | exact .eqRefl _
    · simp only [F,Fm.subst_eq,preSub,PTm.subst_add,PTm.subst_succ,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      apply Prf.impI
      refine Prf.eqTrans ?_ ((sumNext _ _ _).eqTrans ((congrAdd (.eqRefl _)
        (late _ _ _ _ _ _ _ _ (le_add_right _ _))).eqTrans ((add_zero _).eqTrans Prf.hyp1)))
      apply congrApp; intro i; fin_cases i <;> first | exact add_succ _ _ | exact .eqRefl _
  simpa only [F,Fm.subst_eq,preSub,PTm.subst_add,PTm.subst_succ,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using out

/-- At arbitrary object degrees the natural, un-reduced top coefficient is exactly one. -/
theorem leading (p e a h b w : PTm n) : Γ ⊢[PRAAx] conv (e+h) p e a h b w ≐ one := by
  refine (full _ _ _ _ _ _ _).eqTrans <| Prf.eqTrans ?_ ((after h (e+h) p e a h b w).eqTrans
    ((sumNext _ _ _).eqTrans ((congrAdd (start _ _ _ _ _ _) (center _ _ _ _ _ _)).eqTrans (zero_add _))))
  apply congrApp; intro i; fin_cases i <;> first | exact (succ_add _ _).eqSymm | exact .eqRefl _

#print axioms independent
#print axioms leading
private abbrev dataVec (p e a h b : PTm n) := ![p,e,a,h,b]
private abbrev raw : PTm 6 := conv (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) zero
private abbrev row : PTm 2 :=
  Syn.subst (Matrix.vecCons (var 0) (pairVectorField 4 (var 1))) raw
def productWord (p e a h b : PTm n) :=
  pack row (e+h) (pairVector 4 (dataVec p e a h b)) p

private theorem subWord {l : Nat} (σ : Fin n → PTm l) (p e a h b : PTm n) :
    Syn.subst σ (productWord p e a h b) = productWord (Syn.subst σ p) (Syn.subst σ e)
      (Syn.subst σ a) (Syn.subst σ h) (Syn.subst σ b) := by
  change Syn.subst σ (pack row _ (pairT p (pairT e (pairT a (pairT h b)))) p) = _
  simp only [subst_pack, PTm.subst_add, subst_pairT]; rfl

private theorem bodyRead (j p e a h b : PTm n) :
    Γ ⊢[PRAAx] inst2 row j (pairVector 4 (dataVec p e a h b)) ≐ conv j p e a h b zero := by
  refine (subst_pairVector_eq raw j (dataVec p e a h b)).eqTrans ?_
  have sub {m l : Nat} (σ : Fin m → PTm l) (i P E A H B W : PTm m) :
      Syn.subst σ (conv i P E A H B W) = conv (Syn.subst σ i) (Syn.subst σ P) (Syn.subst σ E)
        (Syn.subst σ A) (Syn.subst σ H) (Syn.subst σ B) (Syn.subst σ W) := by
    change app _ _ = app _ _; congr 1; funext z; fin_cases z <;> rfl
  simp only [raw,sub,PTm.subst_zero,Syn.subst_var]
  exact .eqRefl _

/-- The arithmetic product constructor has exactly the mandatory output width. -/
theorem bound (s e a h b : PTm n) :
    Γ ⊢[PRAAx] lt (productWord (succ s) e a h b) (power (succ s) (e+h)) :=
  lt_congr (.eqRefl _) (powersAgree _ _).eqSymm (wordBound row _ _ s)

private theorem lowerColumn (j s e a h b : PTm n) (inside : Γ ⊢[PRAAx] lt j (e+h)) :
    Γ ⊢[PRAAx] column j (succ s) e a h b (productWord (succ s) e a h b) := by
  let p := succ s
  let w := productWord p e a h b
  exact (cgR (independent j p e a h b w zero) (.eqRefl _)).eqTrans <|
    (remaindersAgree _ s).eqTrans <| (congrAp2 remF (bodyRead j p e a h b).eqSymm (.eqRefl _)).eqTrans <|
    (readCoefficient row (e+h) j _ s inside).eqSymm

private theorem indexCg (j k p e a h b w : PTm n) (eq : Γ ⊢[PRAAx] j ≐ k) :
    Γ ⊢[PRAAx] conv j p e a h b w ≐ conv k p e a h b w := by
  apply congrApp; intro i; fin_cases i <;> first | exact eq | exact .eqRefl _

private theorem allColumns (j s e a h b : PTm n) (inside : Γ ⊢[PRAAx] le j (e+h)) :
    Γ ⊢[PRAAx] column j (succ (succ s)) e a h b (productWord (succ (succ s)) e a h b) := by
  let p := succ (succ s)
  let w := productWord p e a h b
  refine .orE (lt_or_eq_of_le inside) (lowerColumn _ _ _ _ _ _ Prf.hyp0) ?_
  let Δ := (j ≐ e+h) :: Γ
  have eq : Δ ⊢[PRAAx] j ≐ e+h := Prf.hyp0
  have small : Δ ⊢[PRAAx] lt one p := (succ_monus_succ _ _).eqTrans ((succ_monus_succ _ _).eqTrans (zero_le _))
  have head := ((indexCg j (e+h) p e a h b w eq).eqTrans (leading p e a h b w))
  have unitRem := (witness (Γ := Δ) one p zero one
    (((zero_add _).eqSymm).eqTrans (congrAdd (zero_mul _).eqSymm (.eqRefl _))) small).andE₂
  refine (cgR head (.eqRefl _)).eqTrans (unitRem.eqTrans ((coefficientLeading p (e+h) w).eqSymm.eqTrans ?_))
  apply congrApp; intro i; fin_cases i <;> first | exact .eqRefl _ | exact eq.eqSymm

/-- The literal packet accepts the constructed product for all object degrees, both
lower words and every base at least two, including composite bases. -/
theorem accepted (s e a h b : PTm n) :
    Γ ⊢[PRAAx] app productEquals (six (succ (succ s)) e a h b (productWord (succ (succ s)) e a h b)) ≐ one := by
  apply productIntro
  apply Prf.impI
  simpa only [Syn.shift, subWord, PTm.subst_succ] using
    (allColumns (Γ := le (var 0) (Syn.shift e+Syn.shift h) :: Γ.map Fm.shift) (var 0)
      (Syn.shift s) (Syn.shift e) (Syn.shift a) (Syn.shift h) (Syn.shift b) Prf.hyp0)

/-- The product test is functional on canonical target words. -/
theorem unique (s e a h b u v : PTm n)
    (hu : Γ ⊢[PRAAx] lt u (pw (succ s) (e+h))) (hv : Γ ⊢[PRAAx] lt v (pw (succ s) (e+h)))
    (au : Γ ⊢[PRAAx] app productEquals (six (succ s) e a h b u) ≐ one)
    (av : Γ ⊢[PRAAx] app productEquals (six (succ s) e a h b v) ≐ one) : Γ ⊢[PRAAx] u ≐ v := by
  apply wordExt s (e+h) u v hu hv
  apply Prf.impI
  let j : PTm (n+1) := var 0
  let Δ := lt j (Syn.shift (e+h)) :: Γ.map Fm.shift
  have order : Δ ⊢[PRAAx] le j (Syn.shift e + Syn.shift h) := by
    have d : Δ ⊢[PRAAx] lt j (Syn.shift (e+h)) := Prf.hyp0
    simpa only [Syn.shift,PTm.subst_add] using (LeanProofs.IPRA.le_trans (le_succ_self _) d)
  have transport (w : PTm n) (aw : Γ ⊢[PRAAx] app productEquals (six (succ s) e a h b w) ≐ one) :
      Δ ⊢[PRAAx] app productEquals (six (succ (Syn.shift s)) (Syn.shift e) (Syn.shift a)
         (Syn.shift h) (Syn.shift b) (Syn.shift w)) ≐ one := by
    have h' := (Order.shift_eq aw).wk (ψ := lt j (Syn.shift (e+h)))
    have shOne : Syn.shift (one : PTm n) = one := by simp [Syn.shift,LeanProofs.IPRA.one]
    rw [shOne] at h'
    refine Prf.eqTrans ?_ h'
    apply congrApp; intro i; fin_cases i <;> exact .eqRefl _
  have c₁ := productColumn _ _ _ _ _ _ j order (transport u au)
  have c₂ := productColumn _ _ _ _ _ _ j order (transport v av)
  simpa only [Δ,j,Syn.shift,PTm.subst_add] using
    (c₁.eqSymm.eqTrans <| (cgR (independent _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans c₂)

#print axioms bound
#print axioms accepted
#print axioms unique


/-- The contribution of the lower coefficients of the divisor in column e+t. -/
abbrev lowerSum (t p e a h b w : PTm n) := pre e (e+t) p e a h b w

/-- Upper-triangular coefficient equation. It includes the zero-degree divisor. -/
theorem triangular (p e a h b w t : PTm n) :
    Γ ⊢[PRAAx] conv (e+t) p e a h b w ≐ lowerSum t p e a h b w + C p h b t := by
  have sec : Γ ⊢[PRAAx] C p h b (monus (e+t) e) ≐ C p h b t := by
    apply congrApp; intro i; fin_cases i <;> first | exact .eqRefl _ | exact add_monus' _ _
  have middle := (readRow (Γ := Γ) e (e+t) p e a h b w).eqTrans <|
    (congrMul (coefficientLeading p e a) sec).eqTrans (one_mul _)
  refine (full _ _ _ _ _ _ _).eqTrans <| Prf.eqTrans ?_ ((after t (e+t) p e a h b w).eqTrans
    ((sumNext _ _ _).eqTrans (congrAdd (.eqRefl _) middle)))
  apply congrApp; intro i; fin_cases i <;> first | exact (succ_add _ _).eqSymm | exact .eqRefl _

private theorem strip (q x s : PTm n) : Γ ⊢[PRAAx] R (q*succ s+x) (succ s) ≐ R x (succ s) := by
  let p := succ s
  have d := euclidean (Γ := Γ) x s
  have eq := (congrAdd (Prf.eqRefl (q*p)) d.andE₁).eqTrans <|
    (add_assoc _ _ _).eqSymm.eqTrans <| congrAdd (add_mul _ _ _).eqSymm (.eqRefl _)
  exact (divideWitness _ s (q+Q x p) (R x p) eq d.andE₂).andE₂

/-- Invert the next digit by a total, nonnegative modular subtraction. -/
def solveDigit (P y p : PTm n) := R (y+monus p (R P p)) p

theorem recover (P y x s : PTm n) (xs : Γ ⊢[PRAAx] lt x (succ s))
    (ok : Γ ⊢[PRAAx] R (P+x) (succ s) ≐ y) :
    Γ ⊢[PRAAx] solveDigit P y (succ s) ≐ x := by
  let p := succ s
  let r := R P p
  let u := monus p r
  let q := Q P p
  let z := Q (P+x) p
  have d := euclidean (Γ := Γ) P s
  have d' := euclidean (Γ := Γ) (P+x) s
  have paid : Γ ⊢[PRAAx] p ≐ r+u := eq_add_of_le (LeanProofs.IPRA.le_trans (le_succ_self r) d.andE₂)
  have left : Γ ⊢[PRAAx] z*p+(y+u) ≐ (P+x)+u :=
    (add_assoc _ _ _).eqSymm.eqTrans (congrAdd ((congrAdd (.eqRefl _) ok.eqSymm).eqTrans d'.andE₁.eqSymm) (.eqRefl _))
  have right : Γ ⊢[PRAAx] (P+x)+u ≐ (succ q)*p+x := by
    refine (congrAdd (congrAdd d.andE₁ (.eqRefl _)) (.eqRefl _)).eqTrans ?_
    have alg (Q P' R' X U : PTm n) : Γ ⊢[PRAAx] ((Q*P'+R')+X)+U ≐ (Q*P'+(R'+U))+X := by
      apply deriveNat; ipra_simps; ring
    exact (alg q p r x u).eqTrans ((congrAdd (congrAdd (.eqRefl _) paid.eqSymm) (.eqRefl _)).eqTrans
      (congrAdd (show Γ ⊢[PRAAx] q*p+p ≐ (succ q)*p by apply deriveNat; ipra_simps; ring) (.eqRefl _)))
  have low := (divideWitness x s zero x ((zero_add _).eqSymm.eqTrans (congrAdd (zero_mul _).eqSymm (.eqRefl _))) xs).andE₂
  exact (strip z (y+u) s).eqSymm.eqTrans <| (cgR (left.eqTrans right) (.eqRefl _)).eqTrans <|
    (strip (succ q) x s).eqTrans low

/-- Every accepted monic product forces each lower digit of its quotient by an
explicit modular subtraction that refers only to strictly higher quotient digits. -/
theorem quotientColumn (s e a h b w t : PTm n) (inside : Γ ⊢[PRAAx] lt t h)
    (ok : Γ ⊢[PRAAx] app productEquals (six (succ s) e a h b w) ≐ one) :
    Γ ⊢[PRAAx] solveDigit (lowerSum t (succ s) e a h b w) (C (succ s) (e+h) w (e+t)) (succ s) ≐
      digitAt b (succ s) t := by
  let p := succ s
  have ht := LeanProofs.IPRA.le_trans (le_succ_self _) inside
  have hit := productColumn p e a h b w (e+t) (add_le_add_left _ ht) ok
  have col := coefficientDigit s t h b inside
  have swap := (triangular (Γ := Γ) p e a h b w t).eqTrans (congrAdd (.eqRefl _) col)
  exact recover _ _ _ _ (div_mod _ s).andE₂ ((cgR swap.eqSymm (.eqRefl _)).eqTrans hit)

#print axioms triangular
#print axioms recover
#print axioms quotientColumn


private theorem highFactor (b s u d : PTm n) :
    Γ ⊢[PRAAx] high b (succ s) (u+d) ≐ quo (high b (succ s) u) (pw (succ s) d) := by
  exact (congrAp2 quoF (.eqRefl _) (pw_add _ _ _)).eqTrans <|
    (div_mod_mul (x := b) (pos_pw (succ_pos s) u) (pos_pw (succ_pos s) d)).andE₁

private theorem digitFromHigh (s u j b v : PTm n)
    (inside : Γ ⊢[PRAAx] le u j) (agree : Γ ⊢[PRAAx] high b (succ s) u ≐ high v (succ s) u) :
    Γ ⊢[PRAAx] digitAt b (succ s) j ≐ digitAt v (succ s) j := by
  let p := succ s
  let d := monus j u
  have decomp (w : PTm n) : Γ ⊢[PRAAx] high w p j ≐ quo (high w p u) (pw p d) :=
    (congrAp2 quoF (.eqRefl _) (congrAp2 powF (eq_add_of_le inside) (.eqRefl _))).eqTrans (highFactor _ _ _ _)
  exact congrAp2 remF ((decomp b).eqTrans ((congrAp2 quoF agree (.eqRefl _)).eqTrans (decomp v).eqSymm)) (.eqRefl _)

private theorem highCoefficients (s u h j b v : PTm n)
    (inside : Γ ⊢[PRAAx] le u j) (agree : Γ ⊢[PRAAx] high b (succ s) u ≐ high v (succ s) u) :
    Γ ⊢[PRAAx] C (succ s) h b j ≐ C (succ s) h v j := by
  let p := succ s
  refine .orE (lt_or_le j h) ?_ ?_
  · have idx : lt j h :: Γ ⊢[PRAAx] lt j h := Prf.hyp0
    exact (coefficientDigit _ _ _ _ idx).eqTrans <| (digitFromHigh s u j b v inside.wk agree.wk).eqTrans <|
      (coefficientDigit _ _ _ _ idx).eqSymm
  · refine .orE (lt_or_eq_of_le (show le h j :: Γ ⊢[PRAAx] le h j from Prf.hyp0)) ?_ ?_
    · have idx : lt h j :: le h j :: Γ ⊢[PRAAx] lt h j := Prf.hyp0
      exact (coefficientAbove _ _ _ _ idx).eqTrans (coefficientAbove _ _ _ _ idx).eqSymm
    · have eq : (h ≐ j) :: le h j :: Γ ⊢[PRAAx] h ≐ j := Prf.hyp0
      have cg (w : PTm n) : (h ≐ j) :: le h j :: Γ ⊢[PRAAx] C p h w j ≐ C p h w h := by
        apply congrApp; intro i; fin_cases i <;> first | exact .eqRefl _ | exact eq.eqSymm
      exact (cg b).eqTrans <| (coefficientLeading _ _ _).eqTrans <| (coefficientLeading _ _ _).eqSymm.eqTrans (cg v).eqSymm

private theorem largerIndex (i e t : PTm n) (ie : Γ ⊢[PRAAx] lt i e) :
    Γ ⊢[PRAAx] lt t (monus (e+t) i) := by
  let d := monus e (succ i)
  have shape : Γ ⊢[PRAAx] e+t ≐ i+(succ t+d) := by
    refine (congrAdd (eq_add_of_le ie) (.eqRefl _)).eqTrans ?_
    have alg (I D T : PTm n) : Γ ⊢[PRAAx] (succ I+D)+T ≐ I+(succ T+D) := by
      apply deriveNat; ipra_simps; ring
    exact alg i d t
  exact le_congr (.eqRefl _) (monus_of_eq shape).eqSymm (le_add_right _ _)

/-- Prefix e of column e+t depends only on the upper part of the proposed quotient. -/
theorem suffix (s t e a h b v w : PTm n)
    (agree : Γ ⊢[PRAAx] high b (succ s) (succ t) ≐ high v (succ s) (succ t)) :
    Γ ⊢[PRAAx] lowerSum t (succ s) e a h b w ≐ lowerSum t (succ s) e a h v w := by
  let p := succ s
  let F : Fm PTm (n+1) := pre (var 0) (Syn.shift (e+t)) (Syn.shift p) (Syn.shift e) (Syn.shift a)
    (Syn.shift h) (Syn.shift b) (Syn.shift w) ≐ pre (var 0) (Syn.shift (e+t)) (Syn.shift p) (Syn.shift e)
      (Syn.shift a) (Syn.shift h) (Syn.shift v) (Syn.shift w)
  have out : Γ ⊢[PRAAx] F.subst (Syn.inst e) := by
    apply qfIndUpTo e (P := F) trivial
    · simp only [F,Fm.subst_eq,preSub,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact (sumZero _ _).eqTrans (sumZero _ _).eqSymm
    · simp only [F,Fm.subst_eq,preSub,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      apply Prf.impI
      let i : PTm (n+1) := var 0
      let Δ := lt i (Syn.shift e) :: F :: Γ.map Fm.shift
      have same : Δ ⊢[PRAAx] high (Syn.shift b) (succ (Syn.shift s)) (succ (Syn.shift t)) ≐
            high (Syn.shift v) (succ (Syn.shift s)) (succ (Syn.shift t)) := by
        simpa only [Δ,Syn.shift,subst_high,PTm.subst_succ] using (Order.shift_eq agree).wk.wk (ψ := lt i (Syn.shift e)) (Γ := F :: Γ.map Fm.shift)
      have guard : Δ ⊢[PRAAx] lt i (Syn.shift e) := Prf.hyp0
      have c := highCoefficients _ _ (Syn.shift h) _ _ _ (largerIndex i _ (Syn.shift t) guard) same
      have cg := (readRow (Γ := Δ) i (Syn.shift e + Syn.shift t) (succ (Syn.shift s)) (Syn.shift e)
        (Syn.shift a) (Syn.shift h) (Syn.shift b) (Syn.shift w)).eqTrans <|
          (congrMul (.eqRefl _) c).eqTrans (readRow _ _ _ _ _ _ _ (Syn.shift w)).eqSymm
      have shadd : Syn.shift (e+t) = Syn.shift e + Syn.shift t := by simp [Syn.shift]
      have shbase : Syn.shift p = succ (Syn.shift s) := by simp [Syn.shift,p]
      rw [← shadd,← shbase] at cg
      exact (sumNext _ _ _).eqTrans ((congrAdd (show Δ ⊢[PRAAx] _ from Prf.hyp1) cg).eqTrans (sumNext _ _ _).eqSymm)
  simpa only [F,Fm.subst_eq,preSub,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using out

private theorem highStep (b s t : PTm n) :
    Γ ⊢[PRAAx] high b (succ s) t ≐ (succ s) * high b (succ s) (succ t) + digitAt b (succ s) t := by
  let p := succ s
  have next : Γ ⊢[PRAAx] high b p (succ t) ≐ quo (high b p t) p :=
    (congrAp2 quoF (.eqRefl _) (pw_succ _ _)).eqTrans
      (div_mod_mul (x := b) (pos_pw (succ_pos s) t) (Prf.eqRefl p)).andE₁
  exact (div_mod (high b p t) s).andE₁.eqTrans <| congrAdd (congrMul (.eqRefl _) next.eqSymm) (.eqRefl _)

private theorem solveCong {P U y p : PTm n} (eq : Γ ⊢[PRAAx] P ≐ U) :
    Γ ⊢[PRAAx] solveDigit P y p ≐ solveDigit U y p :=
  cgR (congrAdd (.eqRefl _) (congrMonus (.eqRefl _) (cgR eq (.eqRefl _)))) (.eqRefl _)

private theorem subLower {l : Nat} (σ : Fin n → PTm l) (t p e a h b w : PTm n) :
    Syn.subst σ (lowerSum t p e a h b w) = lowerSum (Syn.subst σ t) (Syn.subst σ p) (Syn.subst σ e)
      (Syn.subst σ a) (Syn.subst σ h) (Syn.subst σ b) (Syn.subst σ w) := by
  simp only [lowerSum,preSub,PTm.subst_add]

private theorem subC {l : Nat} (σ : Fin n → PTm l) (p e a j : PTm n) :
    Syn.subst σ (C p e a j) = C (Syn.subst σ p) (Syn.subst σ e) (Syn.subst σ a) (Syn.subst σ j) := by
  change app _ _ = app _ _; congr 1; funext i; fin_cases i <;> rfl

private theorem subSolve {l : Nat} (σ : Fin n → PTm l) (P y p : PTm n) :
    Syn.subst σ (solveDigit P y p) = solveDigit (Syn.subst σ P) (Syn.subst σ y) (Syn.subst σ p) := by
  have sq (a b : PTm n) : Syn.subst σ (Q a b) = Q (Syn.subst σ a) (Syn.subst σ b) := by
    change app _ _ = app _ _; congr 1; funext i; fin_cases i <;> rfl
  simp only [solveDigit,GRHPort.Division.R,PTm.subst_monus,PTm.subst_add,PTm.subst_mul,sq]

def update (t z p e a h w : PTm n) :=
  let provisional := pw p (succ t)*z
  p*z+solveDigit (lowerSum t p e a h provisional w) (C p (e+h) w (e+t)) p

private theorem subUpdate {l : Nat} (σ : Fin n → PTm l) (t z p e a h w : PTm n) :
    Syn.subst σ (update t z p e a h w) = update (Syn.subst σ t) (Syn.subst σ z) (Syn.subst σ p)
      (Syn.subst σ e) (Syn.subst σ a) (Syn.subst σ h) (Syn.subst σ w) := by
  simp only [update,subLower,subC,subSolve,PTm.subst_succ,PTm.subst_mul,PTm.subst_add,pw,subst_ap2]

theorem updateExact (s t e a h b w z : PTm n)
    (inside : Γ ⊢[PRAAx] lt t h) (correct : Γ ⊢[PRAAx] z ≐ high b (succ s) (succ t))
    (ok : Γ ⊢[PRAAx] app productEquals (six (succ s) e a h b w) ≐ one) :
    Γ ⊢[PRAAx] update t z (succ s) e a h w ≐ high b (succ s) t := by
  let p := succ s
  let scale := pw p (succ t)
  have same : Γ ⊢[PRAAx] high (scale*z) p (succ t) ≐ high b p (succ t) :=
    (quo_eq_mul (pos_pw (succ_pos s) (succ t)) (.eqRefl _)).eqTrans correct
  have recov := (solveCong (y := C p (e+h) w (e+t)) (p := p) (suffix s t e a h _ _ w same)).eqTrans
    (quotientColumn s e a h b w t inside ok)
  exact (congrAdd (congrMul (.eqRefl _) correct) recov).eqTrans (highStep _ _ _).eqSymm

#print axioms suffix
#print axioms updateExact

private abbrev step : PTm 7 := update (monus (var 5) (succ (var 0))) (var 1) (var 2) (var 3)
  (var 4) (var 5) (var 6)
private abbrev params (p e a h w : PTm n) := ![p,e,a,h,w]
def stage (k p e a h w : PTm n) := app (recDef (zero : PTm 5) step) (push k (params p e a h w))
private theorem subStage {l : Nat} (σ : Fin n → PTm l) (k p e a h w : PTm n) :
    Syn.subst σ (stage k p e a h w) = stage (Syn.subst σ k) (Syn.subst σ p) (Syn.subst σ e)
      (Syn.subst σ a) (Syn.subst σ h) (Syn.subst σ w) := by
  change app _ _ = app _ _; congr 1; funext i; fin_cases i <;> rfl

private theorem stageZero (p e a h w : PTm n) : Γ ⊢[PRAAx] stage zero p e a h w ≐ zero := by
  simpa only [stage,push,PTm.subst_zero] using (rec_zero (Γ := Γ) (zero : PTm 5) step (params p e a h w))
private theorem stageNext (k p e a h w : PTm n) : Γ ⊢[PRAAx] stage (succ k) p e a h w ≐
    update (monus h (succ k)) (stage k p e a h w) p e a h w := by
  have out := rec_succ_vecCons (Γ := Γ) (zero : PTm 5) step k (params p e a h w)
  simp only [step,subUpdate,PTm.subst_monus,PTm.subst_succ,Syn.subst_var] at out
  exact out

private theorem stageAdvance (s k e a h b w : PTm n) (inside : Γ ⊢[PRAAx] lt k h)
    (prior : Γ ⊢[PRAAx] stage k (succ s) e a h w ≐ high b (succ s) (monus h k))
    (ok : Γ ⊢[PRAAx] app productEquals (six (succ s) e a h b w) ≐ one) :
    Γ ⊢[PRAAx] stage (succ k) (succ s) e a h w ≐ high b (succ s) (monus h (succ k)) :=
  (stageNext _ _ _ _ _ _).eqTrans (updateExact s _ e a h b w _ (monus_succ_lt _ _ inside)
    (prior.eqTrans (congrAp2 quoF (.eqRefl _) (congrAp2 powF (monus_succ_of_lt inside) (.eqRefl _)))) ok)

private theorem shiftOK (s e a h b w : PTm n)
    (ok : Γ ⊢[PRAAx] app productEquals (six (succ s) e a h b w) ≐ one) :
    Γ.map Fm.shift ⊢[PRAAx] app productEquals (six (succ (Syn.shift s)) (Syn.shift e) (Syn.shift a)
      (Syn.shift h) (Syn.shift b) (Syn.shift w)) ≐ one := by
  have hh := Order.shift_eq ok
  have shOne : Syn.shift (one : PTm n) = one := by simp [Syn.shift,LeanProofs.IPRA.one]
  rw [shOne] at hh
  refine Prf.eqTrans ?_ hh
  apply congrApp; intro i; fin_cases i <;> exact .eqRefl _

/-- A descending scan of h columns computes every accepted canonical quotient word. -/
theorem normalizedQuotient (s e a h b w : PTm n)
    (sm : Γ ⊢[PRAAx] lt b (power (succ s) h))
    (ok : Γ ⊢[PRAAx] app productEquals (six (succ s) e a h b w) ≐ one) :
    Γ ⊢[PRAAx] stage h (succ s) e a h w ≐ b := by
  let p := succ s
  let F : Fm PTm (n+1) := stage (var 0) (succ (Syn.shift s)) (Syn.shift e) (Syn.shift a)
    (Syn.shift h) (Syn.shift w) ≐ high (Syn.shift b) (succ (Syn.shift s)) (monus (Syn.shift h) (var 0))
  have out : Γ ⊢[PRAAx] F.subst (Syn.inst h) := by
    apply qfIndUpTo h (P := F) trivial
    · simp only [F,Fm.subst_eq,subStage,subst_high,PTm.subst_monus,PTm.subst_succ,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      have small := lt_congr (.eqRefl _) (powersAgree _ _) sm
      have head := (div_mod_of_lt (pos_pw (succ_pos s) h) small).andE₁
      exact (stageZero _ _ _ _ _).eqTrans (head.eqSymm.eqTrans
        (congrAp2 quoF (.eqRefl _) (congrAp2 powF (monus_zero _).eqSymm (.eqRefl _))))
    · simp only [F,Fm.subst_eq,subStage,subst_high,PTm.subst_monus,PTm.subst_succ,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      apply Prf.impI
      exact stageAdvance _ _ _ _ _ _ _ Prf.hyp0 Prf.hyp1 (shiftOK _ _ _ _ _ _ ok).wk.wk
  simp only [F,Fm.subst_eq,subStage,subst_high,PTm.subst_monus,PTm.subst_succ,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at out
  have pow1 := (congrAp2 (Γ := Γ) powF (monus_self h) (.eqRefl p)).eqTrans (pw_zero p)
  have oneQ : Γ ⊢[PRAAx] quo b one ≐ b := quo_eq_mul (.eqRefl one) (one_mul b).eqSymm
  exact out.eqTrans ((congrAp2 quoF (.eqRefl _) pow1).eqTrans oneQ)

/-- Product multiplication by a monic is injective on canonical words of a fixed
object degree at each positive modulus. -/
theorem cancelMonic (s e a h b v w : PTm n)
    (bs : Γ ⊢[PRAAx] lt b (power (succ s) h)) (vs : Γ ⊢[PRAAx] lt v (power (succ s) h))
    (ob : Γ ⊢[PRAAx] app productEquals (six (succ s) e a h b w) ≐ one)
    (ov : Γ ⊢[PRAAx] app productEquals (six (succ s) e a h v w) ≐ one) : Γ ⊢[PRAAx] b ≐ v :=
  (normalizedQuotient _ _ _ _ _ _ bs ob).eqSymm.eqTrans (normalizedQuotient _ _ _ _ _ _ vs ov)

#print axioms normalizedQuotient
#print axioms cancelMonic


private theorem stageBoundStep (k p0 e a h w : PTm n) (old : Γ ⊢[PRAAx]
    lt (stage k (succ p0) e a h w) (pw (succ p0) k)) : Γ ⊢[PRAAx]
    lt (stage (succ k) (succ p0) e a h w) (pw (succ p0) (succ k)) := by
  let p := succ p0
  let z := stage k p e a h w
  let t := monus h (succ k)
  let U := lowerSum t p e a h (pw p (succ t)*z) w
  let y := C p (e+h) w (e+t)
  have digitSmall : Γ ⊢[PRAAx] lt (solveDigit U y p) p :=
    (euclidean (y+monus p (R U p)) p0).andE₂
  have within := Order.mul_add_lt_mul old digitSmall
  exact lt_congr ((congrAdd (mul_comm z p) (.eqRefl _)).eqTrans (stageNext k p e a h w).eqSymm)
    (pw_succ _ _).eqSymm within

/-- Each intermediate descending quotient is a canonical k-digit word. -/
theorem stageBound (k s e a h w : PTm n) : Γ ⊢[PRAAx]
    lt (stage k (succ s) e a h w) (power (succ s) k) := by
  let F : Fm PTm (n+1) := lt (stage (var 0) (succ (Syn.shift s)) (Syn.shift e) (Syn.shift a)
    (Syn.shift h) (Syn.shift w)) (pw (succ (Syn.shift s)) (var 0))
  have out : Γ ⊢[PRAAx] F.subst (Syn.inst k) := by
    apply qfIndUpTo k (P := F) (lt_QF _ _)
    · simp only [F,subst_lt,subStage,pw,subst_ap2,PTm.subst_succ,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact lt_congr (stageZero _ _ _ _ _).eqSymm (pw_zero _).eqSymm (le_refl _)
    · simp only [F,subst_lt,subStage,pw,subst_ap2,PTm.subst_succ,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      apply Prf.impI
      exact stageBoundStep _ _ _ _ _ _ Prf.hyp1
  simp only [F,subst_lt,subStage,pw,subst_ap2,PTm.subst_succ,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at out
  exact lt_congr (.eqRefl _) (powersAgree _ _).eqSymm out

/-- Equivalence with an ordinary first-order conjunction. The divisor degree guard
is necessary even though h is computed by truncated subtraction. -/
theorem dividesByScan (s e a d w : PTm n) : Γ ⊢[PRAAx]
    ((app divides (five (succ s) e a d w) ≐ one) ⟶
       (le e d ⋏ (app productEquals (six (succ s) e a (monus d e)
          (stage (monus d e) (succ s) e a (monus d e) w) w) ≐ one))) ⋏
    ((le e d ⋏ (app productEquals (six (succ s) e a (monus d e)
          (stage (monus d e) (succ s) e a (monus d e) w) w) ≐ one)) ⟶
       (app divides (five (succ s) e a d w) ≐ one)) := by
  let p := succ s
  let h := monus d e
  let w' := stage h p e a h w
  apply Prf.andI
  · apply Prf.impI
    let D := app divides (five p e a d w) ≐ one
    have hit := divideElim (Γ := D::Γ) p e a d w Prf.hyp0
    have quot := normalizedQuotient s e a h _ w hit.andE₂.andE₁ hit.andE₂.andE₂
    apply Prf.andI hit.andE₁
    refine Prf.eqTrans ?_ hit.andE₂.andE₂
    apply congrApp; intro i; fin_cases i <;> first | exact .eqRefl _ | exact quot
  · apply Prf.impI
    exact divideIntro _ _ _ _ _ w' (Prf.andE₁ Prf.hyp0) (stageBound _ _ _ _ _ _) (Prf.andE₂ Prf.hyp0)

#print axioms stageBound
#print axioms dividesByScan

private theorem addReduce (P D s : PTm n) : Γ ⊢[PRAAx] R (P+D) (succ s) ≐ R (P+R D (succ s)) (succ s) := by
  let p := succ s
  have d := euclidean (Γ := Γ) D s
  have sh : Γ ⊢[PRAAx] P+D ≐ Q D p * p + (P + R D p) := by
    refine (congrAdd (.eqRefl _) d.andE₁).eqTrans ?_
    have shuffle (x y z : PTm n) : Γ ⊢[PRAAx] x + (y+z) ≐ y+(x+z) := by ipra_ring
    exact shuffle _ _ _
  exact (cgR sh (.eqRefl _)).eqTrans <| strip _ _ _

/-- Modular subtraction also solves the equation for every prescribed reduced target digit. -/
theorem realize (P y s : PTm n) (small : Γ ⊢[PRAAx] lt y (succ s)) :
    Γ ⊢[PRAAx] R (P+solveDigit P y (succ s)) (succ s) ≐ y := by
  let p := succ s
  let r := R P p
  let u := monus p r
  let q := Q P p
  have d := euclidean (Γ := Γ) P s
  have paid : Γ ⊢[PRAAx] p ≐ r+u := eq_add_of_le (LeanProofs.IPRA.le_trans (le_succ_self r) d.andE₂)
  have sh : Γ ⊢[PRAAx] P+(y+u) ≐ (succ q)*p + y := by
    refine (congrAdd d.andE₁ (.eqRefl _)).eqTrans ?_
    have alg (Q P' R' Y U : PTm n) : Γ ⊢[PRAAx] (Q*P'+R')+(Y+U) ≐ (Q*P'+(R'+U))+Y := by
      apply deriveNat; ipra_simps; ring
    exact (alg q p r y u).eqTrans ((congrAdd (congrAdd (.eqRefl _) paid.eqSymm) (.eqRefl _)).eqTrans
      (congrAdd (show Γ ⊢[PRAAx] q*p+p ≐ (succ q)*p by apply deriveNat; ipra_simps; ring) (.eqRefl _)))
  have low := (divideWitness y s zero y ((zero_add _).eqSymm.eqTrans (congrAdd (zero_mul _).eqSymm (.eqRefl _))) small).andE₂
  exact (addReduce P (y+u) s).eqSymm.eqTrans <| (cgR sh (.eqRefl _)).eqTrans <| (strip _ _ _).eqTrans low

private theorem divideUpdate (s t z e a h w : PTm n) : Γ ⊢[PRAAx]
    quo (update t z (succ s) e a h w) (succ s) ≐ z ⋏
    (rem (update t z (succ s) e a h w) (succ s) ≐
      solveDigit (lowerSum t (succ s) e a h (pw (succ s) (succ t)*z) w) (C (succ s) (e+h) w (e+t)) (succ s)) := by
  apply div_mod_unique (Prf.eqRefl _)
  exact (euclidean _ s).andE₂

private theorem highZero (b s : PTm n) : Γ ⊢[PRAAx] high b (succ s) zero ≐ b :=
  (congrAp2 quoF (.eqRefl _) (pw_zero _)).eqTrans (quo_eq_mul (.eqRefl one) (one_mul b).eqSymm)

private theorem dropLast (b s l : PTm n) : Γ ⊢[PRAAx] high b (succ s) (succ l) ≐ high (quo b (succ s)) (succ s) l := by
  let p := succ s
  have exp : Γ ⊢[PRAAx] pw p (succ l) ≐ p * pw p l := (pw_succ _ _).eqTrans (mul_comm _ _)
  exact (congrAp2 quoF (.eqRefl _) exp).eqTrans (div_mod_mul (.eqRefl p) (pos_pw (succ_pos s) l)).andE₁

/-- The first k generated digits can be read from any later stage. -/
theorem stagePrefix (s k l e a h w : PTm n) : Γ ⊢[PRAAx]
    high (stage (k+l) (succ s) e a h w) (succ s) l ≐ stage k (succ s) e a h w := by
  let F : Fm PTm (n+1) := high (stage (Syn.shift k+var 0) (succ (Syn.shift s)) (Syn.shift e)
    (Syn.shift a) (Syn.shift h) (Syn.shift w)) (succ (Syn.shift s)) (var 0) ≐
    stage (Syn.shift k) (succ (Syn.shift s)) (Syn.shift e) (Syn.shift a) (Syn.shift h) (Syn.shift w)
  have out : Γ ⊢[PRAAx] F.subst (Syn.inst l) := by
    apply qfIndUpTo l (P := F) trivial
    · simp only [F,Fm.subst_eq,subStage,subst_high,PTm.subst_add,PTm.subst_succ,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      refine (highZero _ _).eqTrans ?_
      apply congrApp; intro i; fin_cases i <;> first | exact add_zero _ | exact .eqRefl _
    · simp only [F,Fm.subst_eq,subStage,subst_high,PTm.subst_add,PTm.subst_succ,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      apply Prf.impI
      let j : PTm (n+1) := var 0
      let Δ := lt j (Syn.shift l) :: F :: Γ.map Fm.shift
      let K := Syn.shift k
      let S := Syn.shift s
      let P := succ S
      let E := Syn.shift e
      let A := Syn.shift a
      let H := Syn.shift h
      let W := Syn.shift w
      have idx : Δ ⊢[PRAAx] stage (K+succ j) P E A H W ≐ stage (succ (K+j)) P E A H W := by
        apply congrApp; intro i; fin_cases i <;> first | exact add_succ _ _ | exact .eqRefl _
      have d := (congrAp2 quoF (idx.eqTrans (stageNext _ _ _ _ _ _)) (.eqRefl _)).eqTrans
        (divideUpdate (Γ := Δ) S _ _ _ _ _ _).andE₁
      exact (dropLast _ _ _).eqTrans <| (congrAp2 quoF d (.eqRefl _)).eqTrans Prf.hyp1
  simpa only [F,Fm.subst_eq,subStage,subst_high,PTm.subst_add,PTm.subst_succ,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using out

private theorem stageAt (s k r N e a h w : PTm n) (idx : Γ ⊢[PRAAx] N ≐ k+r) :
    Γ ⊢[PRAAx] high (stage N (succ s) e a h w) (succ s) r ≐ stage k (succ s) e a h w := by
  refine Prf.eqTrans ?_ (stagePrefix s k r e a h w)
  apply congrAp2 quoF _ (.eqRefl _)
  apply congrApp; intro i; fin_cases i <;> first | exact idx | exact .eqRefl _

/-- Every upper column below the leading one agrees with the prescribed dividend,
even if the divisibility test fails. -/
theorem upperColumn (s e a h w t : PTm n) (inside : Γ ⊢[PRAAx] lt t h) :
    Γ ⊢[PRAAx] column (e+t) (succ s) e a h (stage h (succ s) e a h w) w := by
  let p := succ s
  let k := monus h (succ t)
  let z := stage k p e a h w
  let b := stage h p e a h w
  let y := C p (e+h) w (e+t)
  let scale := pw p (succ t)
  let V := lowerSum t p e a h (scale*z) w
  have shape : Γ ⊢[PRAAx] h ≐ k+succ t := (eq_add_of_le inside).eqTrans (LeanProofs.IPRA.add_comm _ _)
  have shape' : Γ ⊢[PRAAx] h ≐ (succ k)+t := shape.eqTrans ((add_succ _ _).eqTrans (succ_add _ _).eqSymm)
  have high' : Γ ⊢[PRAAx] high b p (succ t) ≐ z := stageAt s k (succ t) h e a h w shape
  have low' : Γ ⊢[PRAAx] high b p t ≐ stage (succ k) p e a h w := stageAt s (succ k) t h e a h w shape'
  have t' : Γ ⊢[PRAAx] monus h (succ k) ≐ t := monus_of_eq shape'
  have next : Γ ⊢[PRAAx] stage (succ k) p e a h w ≐ update t z p e a h w := by
    refine (stageNext k p e a h w).eqTrans ?_
    have congrU (i j : PTm n) (eq : Γ ⊢[PRAAx] i ≐ j) :
        Γ ⊢[PRAAx] update i z p e a h w ≐ update j z p e a h w := by
      have cg := Prf.eqCongr1 (Γ := Γ) (update (var 0) (Syn.shift z) (Syn.shift p) (Syn.shift e)
        (Syn.shift a) (Syn.shift h) (Syn.shift w)) eq
      simpa only [subUpdate,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using cg
    exact congrU _ _ t'
  have digit := (congrAp2 remF (low'.eqTrans next) (Prf.eqRefl p)).eqTrans (divideUpdate s t z e a h w).andE₂
  have common := (quo_eq_mul (pos_pw (succ_pos s) (succ t)) (.eqRefl (scale*z))).eqTrans high'.eqSymm
  have same := suffix s t e a h _ b w common
  have outsmall : Γ ⊢[PRAAx] lt (e+t) (e+h) :=
    le_congr (add_succ _ _ ) (.eqRefl _) (add_le_add_left e inside)
  have ys : Γ ⊢[PRAAx] lt y p :=
    lt_congr (coefficientDigit _ _ _ _ outsmall).eqSymm (.eqRefl _) (div_mod _ s).andE₂
  have raw := (triangular (Γ := Γ) p e a h b w t).eqTrans <|
    congrAdd same.eqSymm ((coefficientDigit _ _ _ _ inside).eqTrans digit)
  exact (cgR raw (.eqRefl _)).eqTrans (realize V y s ys)

#print axioms realize
#print axioms stagePrefix
#print axioms upperColumn


private abbrev residueEntry (j p e a h w : PTm n) :=
  solveDigit (conv j p e a h (stage h p e a h w) w) (C p (e+h) w j) p
private abbrev restRaw : PTm 6 := residueEntry (var 0) (var 1) (var 2) (var 3) (var 4) (var 5)
private abbrev restRow : PTm 2 := Syn.subst (Matrix.vecCons (var 0) (pairVectorField 4 (var 1))) restRaw

/-- An ordinary width-e word with no implicit monic term. -/
def remainderWord (p e a h w : PTm n) := pack restRow e (pairVector 4 (params p e a h w)) p

private theorem remEntry (j p e a h w : PTm n) : Γ ⊢[PRAAx]
    inst2 restRow j (pairVector 4 (params p e a h w)) ≐ residueEntry j p e a h w := by
  refine (subst_pairVector_eq restRaw j (params p e a h w)).eqTrans ?_
  have sub {m l : Nat} (σ : Fin m → PTm l) (i P E A H B W : PTm m) :
      Syn.subst σ (conv i P E A H B W) = conv (Syn.subst σ i) (Syn.subst σ P) (Syn.subst σ E)
        (Syn.subst σ A) (Syn.subst σ H) (Syn.subst σ B) (Syn.subst σ W) := by
    change app _ _ = app _ _; congr 1; funext z; fin_cases z <;> rfl
  simp only [restRaw,residueEntry,subSolve,subC,subStage,sub,PTm.subst_add,Syn.subst_var]
  exact .eqRefl _

theorem remainderBound (s e a h w : PTm n) :
    Γ ⊢[PRAAx] lt (remainderWord (succ s) e a h w) (pw (succ s) e) :=
  wordBound restRow _ _ s

private theorem remainderDigit (s e a h w j : PTm n) (inside : Γ ⊢[PRAAx] lt j e) :
    Γ ⊢[PRAAx] digitAt (remainderWord (succ s) e a h w) (succ s) j ≐ residueEntry j (succ s) e a h w := by
  let p := succ s
  let D := residueEntry j p e a h w
  let u := remainderWord p e a h w
  have sm : Γ ⊢[PRAAx] lt D p := (euclidean _ s).andE₂
  exact (coefficientDigit s j e u inside).eqSymm.eqTrans <| (readCoefficient restRow _ _ _ s inside).eqTrans <|
    (congrAp2 remF (remEntry j p e a h w) (.eqRefl _)).eqTrans (div_mod_of_lt (.eqRefl p) sm).andE₂

/-- All columns strictly below the divisor degree have the required modular difference
as the actual digit of the canonical remainder word. -/
theorem lowerRemainder (s e a h w j : PTm n) (inside : Γ ⊢[PRAAx] lt j e) :
    Γ ⊢[PRAAx] R (conv j (succ s) e a h (stage h (succ s) e a h w) w +
      digitAt (remainderWord (succ s) e a h w) (succ s) j) (succ s) ≐ C (succ s) (e+h) w j := by
  let p := succ s
  have jd := LeanProofs.IPRA.le_trans inside (le_add_right e h)
  have small : Γ ⊢[PRAAx] lt (C p (e+h) w j) p :=
    lt_congr (coefficientDigit _ _ _ _ jd).eqSymm (.eqRefl _) (div_mod _ s).andE₂
  exact (cgR (congrAdd (.eqRefl _) (remainderDigit s e a h w j inside)) (.eqRefl _)).eqTrans
    (realize _ _ s small)

#print axioms remainderBound
#print axioms lowerRemainder


private theorem subRest {l : Nat} (σ : Fin n → PTm l) (p e a h w : PTm n) :
    Syn.subst σ (remainderWord p e a h w) = remainderWord (Syn.subst σ p) (Syn.subst σ e)
      (Syn.subst σ a) (Syn.subst σ h) (Syn.subst σ w) := by
  change Syn.subst σ (pack restRow _ (pairT p (pairT e (pairT a (pairT h w)))) p) = _
  simp only [subst_pack,subst_pairT]; rfl

private theorem digitZero (p j : PTm n) : Γ ⊢[PRAAx] digitAt zero p j ≐ zero :=
  (congrAp2 remF (quo_zero _) (.eqRefl _)).eqTrans (rem_zero _)

private theorem ifRemainder (s e a h w j : PTm n) (inside : Γ ⊢[PRAAx] le j (e+h))
    (hz : Γ ⊢[PRAAx] remainderWord (succ (succ s)) e a h w ≐ zero) :
    Γ ⊢[PRAAx] column j (succ (succ s)) e a h (stage h (succ (succ s)) e a h w) w := by
  let p := succ (succ s)
  let b := stage h p e a h w
  refine .orE (lt_or_le j e) ?_ ?_
  · let Δ := lt j e :: Γ
    have d := (congrAp2 (Γ := Δ) remF (congrAp2 quoF hz.wk (.eqRefl (pw p j))) (.eqRefl p)).eqTrans (digitZero p j)
    have hit := lowerRemainder (Γ := Δ) (succ s) e a h w j Prf.hyp0
    exact (cgR (((congrAdd (.eqRefl _) d).eqTrans (add_zero _)).eqSymm) (.eqRefl _)).eqTrans hit
  · let Δ := le e j :: Γ
    let t := monus j e
    have je : Δ ⊢[PRAAx] le e j := Prf.hyp0
    have eq := eq_add_of_le je
    have bound : Δ ⊢[PRAAx] le t h := Order.monus_le_of_le_add inside.wk
    have cj (k : PTm n) (eq' : Δ ⊢[PRAAx] j ≐ k) (hit : Δ ⊢[PRAAx] column k p e a h b w) :
        Δ ⊢[PRAAx] column j p e a h b w := by
      refine (cgR (indexCg _ _ _ _ _ _ _ _ eq') (.eqRefl _)).eqTrans (hit.eqTrans ?_)
      apply congrApp; intro i; fin_cases i <;> first | exact .eqRefl _ | exact eq'.eqSymm
    apply cj (e+t) eq
    refine .orE (lt_or_eq_of_le bound) (upperColumn _ _ _ _ _ _ Prf.hyp0) ?_
    let Θ := (t ≐ h) :: Δ
    have eqt : Θ ⊢[PRAAx] t ≐ h := Prf.hyp0
    have idx := congrAdd (Prf.eqRefl (Γ := Θ) e) eqt
    have small : Θ ⊢[PRAAx] lt one p := (succ_monus_succ _ _).eqTrans ((succ_monus_succ _ _).eqTrans (zero_le _))
    have unitRem := (witness (Γ := Θ) one p zero one
      (((zero_add _).eqSymm).eqTrans (congrAdd (zero_mul _).eqSymm (.eqRefl _))) small).andE₂
    refine (cgR ((indexCg _ _ _ _ _ _ _ _ idx).eqTrans (leading _ _ _ _ _ _)) (.eqRefl _)).eqTrans
      (unitRem.eqTrans ((coefficientLeading p (e+h) w).eqSymm.eqTrans ?_))
    apply congrApp; intro i; fin_cases i <;> first | exact .eqRefl _ | exact idx.eqSymm

theorem productOfZeroRemainder (s e a h w : PTm n)
    (hz : Γ ⊢[PRAAx] remainderWord (succ (succ s)) e a h w ≐ zero) :
    Γ ⊢[PRAAx] app productEquals (six (succ (succ s)) e a h (stage h (succ (succ s)) e a h w) w) ≐ one := by
  apply productIntro
  apply Prf.impI
  have shifted := (Order.shift_eq hz).wk (ψ := le (var 0) (Syn.shift e+Syn.shift h))
  simp only [Syn.shift,subRest,PTm.subst_succ,PTm.subst_zero] at shifted
  have r := ifRemainder (Syn.shift s) (Syn.shift e) (Syn.shift a) (Syn.shift h) (Syn.shift w) (var 0)
    (show le (var 0) (Syn.shift e + Syn.shift h) :: Γ.map Fm.shift ⊢[PRAAx] _ from Prf.hyp0) shifted
  simpa only [Syn.shift,subStage,PTm.subst_succ] using r

private theorem zeroRestDigit (s e a h w j : PTm n) (ie : Γ ⊢[PRAAx] lt j e)
    (ok : Γ ⊢[PRAAx] app productEquals (six (succ s) e a h (stage h (succ s) e a h w) w) ≐ one) :
    Γ ⊢[PRAAx] digitAt (remainderWord (succ s) e a h w) (succ s) j ≐ zero := by
  let p := succ s
  let V := conv j p e a h (stage h p e a h w) w
  have jle := LeanProofs.IPRA.le_trans (LeanProofs.IPRA.le_trans (le_succ_self _) ie) (le_add_right e h)
  have recovered := recover (Γ := Γ) V (C p (e+h) w j) zero s (one_le_succ s)
    ((cgR (add_zero _) (.eqRefl _)).eqTrans (productColumn _ _ _ _ _ _ _ jle ok))
  exact (remainderDigit _ _ _ _ _ _ ie).eqTrans recovered

theorem zeroRemainderOfProduct (s e a h w : PTm n)
    (ok : Γ ⊢[PRAAx] app productEquals (six (succ s) e a h (stage h (succ s) e a h w) w) ≐ one) :
    Γ ⊢[PRAAx] remainderWord (succ s) e a h w ≐ zero := by
  let p := succ s
  apply wordExt s e _ zero (remainderBound _ _ _ _ _) (pw_one_le (one_le_succ s) e)
  apply Prf.impI
  let j : PTm (n+1) := var 0
  let Δ := lt j (Syn.shift e) :: Γ.map Fm.shift
  have guard : Δ ⊢[PRAAx] lt j (Syn.shift e) := Prf.hyp0
  have sh := (shiftOK _ _ _ _ _ _ ok).wk (ψ := lt j (Syn.shift e))
  simp only [Syn.shift,subStage,PTm.subst_succ] at sh
  have di := zeroRestDigit (Syn.shift s) (Syn.shift e) (Syn.shift a) (Syn.shift h) (Syn.shift w) j guard sh
  have hit := (coefficientDigit (Γ := Δ) (Syn.shift s) j (Syn.shift e) _ guard).eqTrans di
  have back := (coefficientDigit (Γ := Δ) (Syn.shift s) j (Syn.shift e) zero guard).eqTrans (digitZero _ _)
  simpa only [Δ,j,Syn.shift,subRest,PTm.subst_succ,PTm.subst_zero] using hit.eqTrans back.eqSymm

/-- The source divisibility scan is precisely the degree guard together with a
zero ordinary remainder. Positive bases below two are excluded. -/
theorem dividesIffZero (s e a d w : PTm n) : Γ ⊢[PRAAx]
    ((app divides (five (succ (succ s)) e a d w) ≐ one) ⟶
      (le e d ⋏ (remainderWord (succ (succ s)) e a (monus d e) w ≐ zero))) ⋏
    ((le e d ⋏ (remainderWord (succ (succ s)) e a (monus d e) w ≐ zero)) ⟶
      (app divides (five (succ (succ s)) e a d w) ≐ one)) := by
  let p := succ (succ s)
  let h := monus d e
  apply Prf.andI
  · apply Prf.impI
    let Δ := (app divides (five p e a d w) ≐ one) :: Γ
    have got := Prf.impE (Γ := Δ) (dividesByScan (Γ := Δ) (succ s) e a d w).andE₁ Prf.hyp0
    exact Prf.andI got.andE₁ (zeroRemainderOfProduct (Γ := Δ) (succ s) e a h w got.andE₂)
  · apply Prf.impI
    let Δ := (le e d ⋏ (remainderWord p e a h w ≐ zero)) :: Γ
    have hyp : Δ ⊢[PRAAx] le e d ⋏ (remainderWord p e a h w ≐ zero) := Prf.hyp0
    have prod := productOfZeroRemainder (Γ := Δ) s e a h w hyp.andE₂
    exact Prf.impE (dividesByScan (Γ := Δ) (succ s) e a d w).andE₂ (Prf.andI hyp.andE₁ prod)

#print axioms dividesIffZero

private abbrev divisionSentence : Fm PTm 5 :=
  let s : PTm 5 := var 0
  let e : PTm 5 := var 1
  let a : PTm 5 := var 2
  let d : PTm 5 := var 3
  let w : PTm 5 := var 4
  let p := succ (succ s)
  let test := app divides (five p e a d w) ≐ one
  let clear := le e d ⋏ (remainderWord p e a (monus d e) w ≐ zero)
  (test ⟶ clear) ⋏ (clear ⟶ test)

/-- Fully quantified object sequent with an empty object hypothesis list. -/
theorem closedDivision : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 5 divisionSentence :=
  closeUniv 5 (dividesIffZero (var 0) (var 1) (var 2) (var 3) (var 4))

#print axioms closedDivision
end GRHPort.MonicProduct
