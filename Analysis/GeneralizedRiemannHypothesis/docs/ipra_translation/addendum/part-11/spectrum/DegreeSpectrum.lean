import DegreeCut
import IPRADerivations.AnalyticNumberTheory.Primes
import IPRADerivations.Core.EuclidLemma

namespace GRHPort.DegreeSpectrum
open_ipra exports
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open GRHPort.Scan GRHPort.PolynomialMasks GRHPort.BoolElim GRHPort.DegreeCut
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (dvd_fact fact_pos)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
variable {n : Nat} {Γ : List (Fm PTm n)}

private theorem substPre {m : Nat} (σ : Fin n → PTm m) (i p k d w : PTm n) :
    Syn.subst σ (pre i p k d w) = pre (Syn.subst σ i) (Syn.subst σ p)
      (Syn.subst σ k) (Syn.subst σ d) (Syn.subst σ w) := by
  change app _ _ = app _ _
  congr 1; funext j; fin_cases j <;> rfl

private theorem substInner {m : Nat} (σ : Fin n → PTm m) (i t p k d w : PTm n) :
    Syn.subst σ (inner i t p k d w) = inner (Syn.subst σ i) (Syn.subst σ t)
      (Syn.subst σ p) (Syn.subst σ k) (Syn.subst σ d) (Syn.subst σ w) := by
  change app _ _ = app _ _
  congr 1; funext j; fin_cases j <;> rfl

private theorem readEntry (a t p k d w : PTm n) :
    Γ ⊢[PRAAx] terms innerBody (push a (push t (env4 p k d w))) ≐
      app irred (three p (succ t) a) * app divides (five p (succ t) a d w) := by
  let x := push a (push t (env4 p k d w))
  have et : reads (ctx := ["a","t","p","k","d","w"]) (Γ := Γ) (v "t"+1) x (succ t) :=
    (exprAdd (PRA.proj 1 _) (numRead 1 _)).eqTrans (succ_eq_add_one _).eqSymm
  apply exprMul
  · refine (PRA.comp irred _ _).eqTrans (congrApp _ ?_)
    intro j; fin_cases j <;> first | exact et | exact PRA.proj _ _
  · refine (PRA.comp divides _ _).eqTrans (congrApp _ ?_)
    intro j; fin_cases j <;> first | exact et | exact PRA.proj _ _

theorem innerIndependent (i t p k l d w : PTm n) :
    Γ ⊢[PRAAx] inner i t p k d w ≐ inner i t p l d w := by
  let P : Fm PTm (n+1) := inner (var 0) (Syn.shift t) (Syn.shift p) (Syn.shift k)
    (Syn.shift d) (Syn.shift w) ≐ inner (var 0) (Syn.shift t) (Syn.shift p)
    (Syn.shift l) (Syn.shift d) (Syn.shift w)
  have h : Γ ⊢[PRAAx] Fm.all P := by
    refine PRA.qfInd P trivial ?_ ?_
    · simp only [P,Fm.subst_eq,substInner,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact (sumZero _ _).eqTrans (sumZero _ _).eqSymm
    · simp only [P,Fm.subst_eq,substInner,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      let S := @Syn.shift PTm _ n
      have en := (readEntry (Γ := P :: Γ.map Fm.shift) (var 0) (S t) (S p) (S k) (S d) (S w)).eqTrans
        (readEntry (var 0) (S t) (S p) (S l) (S d) (S w)).eqSymm
      exact (sumNext _ _ _).eqTrans ((congrAdd (show P::Γ.map Fm.shift ⊢[PRAAx] P from Prf.hyp0) en).eqTrans (sumNext _ _ _).eqSymm)
  simpa only [P,Fm.subst_eq,substInner,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE i

private abbrev guardE : E ["t","p","k","d","w"] := eqB (modE (v "k") (v "t"+1)) 0
private abbrev mask (t p k d w : PTm n) := terms guardE (push t (env4 p k d w))

private theorem remRead (t p k d w : PTm n) :
    reads (ctx := ["t","p","k","d","w"]) (Γ := Γ) (modE (v "k") (v "t"+1))
      (push t (env4 p k d w)) (rem k (succ t)) := by
  apply Prf.eqTrans _ (GRHPort.StockFermat.remaindersAgree k t)
  apply GRHPort.Division.remainderRead (PRA.proj 2 _)
  exact (exprAdd (PRA.proj 0 _) (numRead 1 _)).eqTrans (succ_eq_add_one _).eqSymm

private theorem rowRead (t p k d w : PTm n) :
    Γ ⊢[PRAAx] atRow t p k d w ≐ (mask t p k d w * succ t) *
      inner (power p (succ t)) t p k d w := by
  let x := push t (env4 p k d w)
  have e : reads (ctx := ["t","p","k","d","w"]) (Γ := Γ) (v "t"+1) x (succ t) :=
    (exprAdd (PRA.proj 0 _) (numRead 1 _)).eqTrans (succ_eq_add_one _).eqSymm
  exact exprMul (exprMul (.eqRefl _) e) (sumRead _ _ _ _ _ (call2 powR (PRA.proj 1 _) e))

private theorem rowCompare (t p k l d w : PTm n)
    (h : Γ ⊢[PRAAx] dvd (succ t) k ⟶ dvd (succ t) l) :
    Γ ⊢[PRAAx] le (atRow t p k d w) (atRow t p l d w) := by
  have hmask : Γ ⊢[PRAAx] le (mask t p k d w) (mask t p l d w) := by
    refine .orE (zero_or_succ (rem k (succ t))) ?_ ?_
    · have dv : _ ⊢[PRAAx] dvd (succ t) l := .impE h.wk Prf.hyp0
      exact le_congr (equalZeros ((remRead _ _ _ _ _).eqTrans Prf.hyp0) (numRead 0 _)).eqSymm
        (equalZeros ((remRead _ _ _ _ _).eqTrans dv) (numRead 0 _)).eqSymm (le_refl one)
    · exact le_congr (unequalSZ ((remRead _ _ _ _ _).eqTrans Prf.hyp0) (numRead 0 _)).eqSymm (.eqRefl _) (zero_le _)
  apply le_congr (rowRead _ _ _ _ _).eqSymm (rowRead _ _ _ _ _).eqSymm
  exact Common.mul_le_mul (Common.mul_le_mul hmask (le_refl _))
    (le_congr (.eqRefl _) (innerIndependent _ _ _ _ _ _ _) (le_refl _))

/-- Every degree seen by the first scan is also seen by the second scan. -/
def covers (d k l : PTm n) : Fm PTm n :=
  Fm.all (le (succ (var 0)) (Syn.shift d) ⟶ dvd (succ (var 0)) (Syn.shift k) ⟶
    dvd (succ (var 0)) (Syn.shift l))

private theorem upShift {m : Nat} (σ : Fin n → PTm m) (x : PTm n) :
    Syn.subst (Syn.up σ) (Syn.shift x) = Syn.shift (Syn.subst σ x) := by
  simp [Syn.subst_shift,Syn.shift_subst]

private theorem coverSub {m : Nat} (σ : Fin n → PTm m) (d k l : PTm n) :
    (covers d k l).subst σ = covers (Syn.subst σ d) (Syn.subst σ k) (Syn.subst σ l) := by
  simp [covers,dvd,rem,upShift,le]

private theorem coverAt {t d k l : PTm n} (h : Γ ⊢[PRAAx] covers d k l)
    (b : Γ ⊢[PRAAx] le (succ t) d) :
    Γ ⊢[PRAAx] dvd (succ t) k ⟶ dvd (succ t) l := by
  have atT := h.allE t
  simp only [Fm.subst_imp,Fm.subst_eq,subst_le,dvd,rem,subst_ap2,PTm.subst_succ,
    PTm.subst_zero,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at atT
  exact .impE atT b

theorem compareFactors (p k l d w : PTm n) (cover : Γ ⊢[PRAAx] covers d k l) :
    Γ ⊢[PRAAx] le (app factorSum (env4 p k d w)) (app factorSum (env4 p l d w)) := by
  let S := @Syn.shift PTm _ n
  let P : Fm PTm (n+1) := le (var 0) (S d) ⟶
    le (pre (var 0) (S p) (S k) (S d) (S w)) (pre (var 0) (S p) (S l) (S d) (S w))
  have h : Γ ⊢[PRAAx] Fm.all P := by
    refine PRA.qfInd P ⟨le_QF _ _, le_QF _ _⟩ ?_ ?_
    · simp only [P,S,Fm.subst_imp,subst_le,substPre,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact .impI (le_congr (sumZero _ _).eqSymm (sumZero _ _).eqSymm (le_refl _))
    · simp only [P,S,Fm.subst_imp,subst_le,substPre,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      apply Prf.impI
      let i : PTm (n+1) := var 0
      let C := le (succ i) (S d) :: P :: Γ.map Fm.shift
      have c : Γ.map Fm.shift ⊢[PRAAx] covers (S d) (S k) (S l) := by
        simpa only [Fm.shift,coverSub,S,Syn.shift] using cover.shift
      have a : C ⊢[PRAAx] P := Prf.hyp1
      have before := a.impE (le_trans (le_succ_self i) Prf.hyp0)
      have current := rowCompare (Γ := C) i (S p) (S k) (S l) (S d) (S w) (coverAt c.wk.wk Prf.hyp0)
      exact le_congr (sumNext _ _ _).eqSymm (sumNext _ _ _).eqSymm (Common.add_le_add before current)
  have z := h.allE d
  simp only [P,S,Fm.subst_imp,subst_le,substPre,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at z
  exact le_congr (factorRead _).eqSymm (factorRead _).eqSymm (z.impE (le_refl d))

private theorem shFact (d : PTm n) : Syn.shift (fact d) = fact (Syn.shift d) := by
  simp only [Syn.shift,fact,subst_ap2,PTm.subst_zero]

private theorem shGcd (k l : PTm n) :
    Syn.shift (gcd k l) = gcd (Syn.shift k) (Syn.shift l) := by
  simp only [Syn.shift,subst_ex2,LeanProofs.ConciseIPRA.PTm.subst_succ]

theorem factorialCeiling (p k d w : PTm n) :
    Γ ⊢[PRAAx] le (app factorSum (env4 p k d w)) (app factorSum (env4 p (fact d) d w)) := by
  apply compareFactors
  apply Prf.allI; apply Prf.impI; apply Prf.impI
  rw [shFact]
  exact dvd_fact Prf.hyp1

private theorem gcdCovers (k d : PTm n) : Γ ⊢[PRAAx] covers d k (gcd k (fact d)) := by
  apply Prf.allI; apply Prf.impI; apply Prf.impI
  rw [shGcd,shFact]
  exact gcd_greatest_at Prf.hyp0 (dvd_fact Prf.hyp1)

private theorem coveredByGcd (k d : PTm n) : Γ ⊢[PRAAx] covers d (gcd k (fact d)) k := by
  apply Prf.allI; apply Prf.impI; apply Prf.impI
  let a := Syn.shift k
  let b := fact (Syn.shift d)
  let i : PTm (n+1) := var 0
  let C := dvd (succ i) (Syn.shift (gcd k (fact d))) :: le (succ i) (Syn.shift d) :: Γ.map Fm.shift
  have g : C ⊢[PRAAx] dvd (succ i) (gcd a b) := by
    simpa only [a,b,shGcd,shFact] using (show C ⊢[PRAAx] dvd (succ i) (Syn.shift (gcd k (fact d))) from Prf.hyp0)
  have v := (common_at (Γ := C) a b i (succ b)).andE₂
  exact (v.impE (.andI g (dvd_congr (terminates_at a b).eqSymm (dvd_zero i)))).andE₁

theorem factorialProjection (p k d w : PTm n) :
    Γ ⊢[PRAAx] app factorSum (env4 p k d w) ≐ app factorSum (env4 p (gcd k (fact d)) d w) :=
  le_antisymm (compareFactors _ _ _ _ _ (gcdCovers _ _))
    (compareFactors _ _ _ _ _ (coveredByGcd _ _))

abbrev literal (d H u b p k : PTm n) := app rootDegree (six d H u b p k)

private theorem literalRead (d H u b s k : PTm n) (hp : Γ ⊢[PRAAx] k ≐ succ (pred k)) :
    Γ ⊢[PRAAx] literal d H u b (succ (succ s)) k ≐
      app factorSum (env4 (succ (succ s)) k d (residue d H u b (succ (succ s)))) := by
  let p := succ (succ s)
  let env := six d H u b p k
  have rd : reads (ctx := ["d","H","u","v","p","k"]) (Γ := Γ)
      (call residueWord [v "d",v "H",v "u",v "v",v "p"]) env (residue d H u b p) := by
    refine (PRA.comp residueWord _ _).eqTrans (congrApp _ ?_)
    intro j; fin_cases j <;> exact PRA.proj _ _
  apply iteS (u := zero)
  · exact topLe (numRead 2 _) (PRA.proj 4 _) ((succ_monus_succ _ _).eqTrans ((succ_monus_succ _ _).eqTrans (zero_le _)))
  apply iteZ (unequalSZ ((PRA.proj 5 _).eqTrans hp) (numRead 0 _))
  refine (PRA.comp factorSum _ _).eqTrans (congrApp _ ?_)
  intro j; fin_cases j <;> first | exact rd | exact PRA.proj _ _

theorem rootMaximum (d H u b s j : PTm n) :
    Γ ⊢[PRAAx] le (literal d H u b (succ (succ s)) (succ j))
      (literal d H u b (succ (succ s)) (fact d)) :=
  le_congr (literalRead _ _ _ _ _ _ (eq_succ_pred (.eqRefl (succ j)))).eqSymm
    (literalRead _ _ _ _ _ _ (fact_pos d)).eqSymm (factorialCeiling _ _ _ _)

theorem rootProjection (d H u b s j : PTm n) :
    Γ ⊢[PRAAx] literal d H u b (succ (succ s)) (succ j) ≐
      literal d H u b (succ (succ s)) (gcd (succ j) (fact d)) := by
  let g := gcd (succ j) (fact d)
  have gp : Γ ⊢[PRAAx] g ≐ succ (pred g) :=
    .orE (zero_or_succ g) (succ_ne_zero' _ (gcd_eq_zero (a := succ j) (b := fact d) Prf.hyp0)) Prf.hyp0
  exact (literalRead _ _ _ _ _ _ (eq_succ_pred (.eqRefl (succ j)))).eqTrans
    ((factorialProjection _ _ _ _).eqTrans (literalRead _ _ _ _ _ _ gp).eqSymm)

abbrev maxFormula : Fm PTm 6 :=
  le (literal (var 0) (var 1) (var 2) (var 3) (succ (succ (var 4))) (succ (var 5)))
    (literal (var 0) (var 1) (var 2) (var 3) (succ (succ (var 4))) (fact (var 0)))

abbrev projectionFormula : Fm PTm 6 :=
  literal (var 0) (var 1) (var 2) (var 3) (succ (succ (var 4))) (succ (var 5)) ≐
    literal (var 0) (var 1) (var 2) (var 3) (succ (succ (var 4))) (gcd (succ (var 5)) (fact (var 0)))

theorem rootMaximumClosed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6 maxFormula :=
  closeUniv 6 (rootMaximum (var 0) (var 1) (var 2) (var 3) (var 4) (var 5))

theorem rootProjectionClosed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 6 projectionFormula :=
  closeUniv 6 (rootProjection (var 0) (var 1) (var 2) (var 3) (var 4) (var 5))

#print axioms rootMaximumClosed
#print axioms rootProjectionClosed
end GRHPort.DegreeSpectrum
