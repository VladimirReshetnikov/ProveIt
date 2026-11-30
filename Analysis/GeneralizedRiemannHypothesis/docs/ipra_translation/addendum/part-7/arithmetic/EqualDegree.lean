import PolynomialMasks
import RadixWords

namespace GRHPort.EqualDegree
open_ipra exports
open LeanProofs.IPRA.Common LeanProofs.IPRA.Division
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open GRHPort.Scan GRHPort.Division GRHPort.Horner GRHPort.PolynomialMasks GRHPort.RadixWords GRHPort.VariableWord
set_option maxRecDepth 25000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
variable {n : Nat} {Γ : List (Fm PTm n)}

private theorem read4 {ctx : List String} {x : Env ctx.length n}
    {a b c d : E ctx} {A B C' D : PTm n}
    (ha : reads (Γ := Γ) a x A) (hb : reads (Γ := Γ) b x B)
    (hc : reads (Γ := Γ) c x C') (hd : reads (Γ := Γ) d x D) :
    reads (Γ := Γ) (call monicAt [a,b,c,d]) x (C A B C' D) := by
  refine (PRA.comp monicAt _ _).eqTrans (congrApp monicAt ?_); intro i
  fin_cases i <;> assumption

private abbrev unitEnv (p e a b w j : PTm n) := push j (six p e a zero b w)
private abbrev termsBefore (p e a b w j u : PTm n) :=
  sumPrefix (program _ summand) u (unitEnv p e a b w j)

private theorem prefixSub {m : Nat} (σ : Fin n → PTm m) (p e a b w j u : PTm n) :
    Syn.subst σ (termsBefore p e a b w j u) = termsBefore (Syn.subst σ p) (Syn.subst σ e)
      (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ w) (Syn.subst σ j) (Syn.subst σ u) := by
  change app _ _ = app _ _; congr 1; funext r; fin_cases r <;> first | rfl | exact PTm.subst_zero _

private theorem earlier (p e a b w j i : PTm n) (ij : Γ ⊢[PRAAx] lt i j) :
    Γ ⊢[PRAAx] terms summand (push i (unitEnv p e a b w j)) ≐ zero := by
  let x := push i (unitEnv p e a b w j)
  have right : reads (Γ := Γ) (call monicAt [v "p",v "h",v "b",v "j"-v "i"] : E ("i"::"j"::pc)) x zero :=
    (read4 (PRA.proj 2 _) (PRA.proj 5 _) (PRA.proj 6 _)
      (exprSub (PRA.proj 1 _) (PRA.proj 0 _))).eqTrans (coefficientAbove p zero b _ (one_le_monus_of_lt _ _ ij))
  exact (exprMul (Prf.eqRefl _) right).eqTrans (mul_zero _)

private theorem last (p e a b w j : PTm n) :
    Γ ⊢[PRAAx] terms summand (push j (unitEnv p e a b w j)) ≐ C p e a j := by
  let x := push j (unitEnv p e a b w j)
  have right : reads (Γ := Γ) (call monicAt [v "p",v "h",v "b",v "j"-v "i"] : E ("i"::"j"::pc)) x one :=
    (read4 (PRA.proj 2 _) (PRA.proj 5 _) (PRA.proj 6 _)
      ((exprSub (PRA.proj 1 _) (PRA.proj 0 _)).eqTrans (monus_self _))).eqTrans (coefficientLeading p zero b)
  exact (exprMul (read4 (PRA.proj 2 _) (PRA.proj 3 _) (PRA.proj 4 _) (PRA.proj 0 _)) right).eqTrans (mul_one_right _)

/-- An arbitrary encoded monic of degree zero acts as the polynomial one. -/
theorem unitConvolution (p e a b w j : PTm n) :
    Γ ⊢[PRAAx] conv j p e a zero b w ≐ C p e a j := by
  let P : Fm PTm (n+1) := termsBefore (Syn.shift p) (Syn.shift e) (Syn.shift a) (Syn.shift b)
    (Syn.shift w) (Syn.shift j) (var 0) ≐ zero
  have out : Γ ⊢[PRAAx] P.subst (Syn.inst j) := by
    apply qfIndUpTo j (P := P) trivial
    · simp only [P,Fm.subst_eq,prefixSub,PTm.subst_zero,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
      exact sumZero _ _
    · simp only [P,Fm.subst_eq,prefixSub,PTm.subst_zero,Syn.subst_var,Syn.repl_zero,subst_repl_shift]
      apply Prf.impI
      exact (sumNext _ _ _).eqTrans
        ((congrAdd Prf.hyp1 (earlier _ _ _ _ _ _ _ Prf.hyp0)).eqTrans (zero_add _))
  simp only [P,Fm.subst_eq,prefixSub,PTm.subst_zero,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at out
  have nrows : reads (Γ := Γ) (v "j"+1 : E ("j"::pc)) (unitEnv p e a b w j) (succ j) :=
    (exprAdd (PRA.proj 0 _) (numRead 1 _)).eqTrans (succ_eq_add_one _).eqSymm
  exact (sumRead "i" _ _ _ _ nrows).eqTrans ((sumNext _ _ _).eqTrans
    ((congrAdd out (last _ _ _ _ _ _)).eqTrans (zero_add _)))

private theorem forcedColumn (s e a w j : PTm n) (je : Γ ⊢[PRAAx] lt j e)
    (ok : Γ ⊢[PRAAx] app divides (five (succ s) e a e w) ≐ one) :
    Γ ⊢[PRAAx] C (succ s) e a j ≐ C (succ s) e w j := by
  let p := succ s
  let b := quotientWord p e a e w
  have test := (divideElim _ _ _ _ _ ok).andE₂.andE₂
  have lower : Γ ⊢[PRAAx] app productEquals (six p e a zero b w) ≐ app productEquals (six p e a (monus e e) b w) := by
    apply congrApp; intro i; fin_cases i <;> first | exact .eqRefl _ | exact (monus_self _).eqSymm
  have jle : Γ ⊢[PRAAx] le j (e+zero) := le_congr (.eqRefl _) (add_zero _).eqSymm (le_trans (le_succ_self _) je)
  have col := productColumn p e a zero b w j jle (lower.eqTrans test)
  have small : Γ ⊢[PRAAx] lt (C p e a j) p :=
    lt_congr (coefficientDigit s j e a je).eqSymm (.eqRefl _) (div_mod _ s).andE₂
  have reduced := (witness (Γ := Γ) (C p e a j) p zero (C p e a j)
    ((zero_add _).eqSymm.eqTrans (congrAdd (zero_mul _).eqSymm (.eqRefl _))) small).andE₂
  have result : Γ ⊢[PRAAx] C p (e+zero) w j ≐ C p e w j := by
    apply congrApp; intro i; fin_cases i <;> first | exact .eqRefl _ | exact add_zero _
  exact reduced.eqSymm.eqTrans <| (cgR (unitConvolution p e a b w j).eqSymm (.eqRefl _)).eqTrans <| col.eqTrans result

/-- Two canonical monic words of the same variable degree coincide if one divides
the other, including over a composite base at least two. -/
theorem sameDegree (s e a w : PTm n)
    (aSmall : Γ ⊢[PRAAx] lt a (power (succ s) e)) (wSmall : Γ ⊢[PRAAx] lt w (power (succ s) e))
    (ok : Γ ⊢[PRAAx] app divides (five (succ s) e a e w) ≐ one) : Γ ⊢[PRAAx] a ≐ w := by
  apply wordExt s e a w (lt_congr (.eqRefl _) (GRHPort.StockFermat.powersAgree _ _) aSmall)
    (lt_congr (.eqRefl _) (GRHPort.StockFermat.powersAgree _ _) wSmall)
  apply Prf.impI
  apply forcedColumn _ _ _ _ _ Prf.hyp0
  have h := (Order.shift_eq ok).wk (ψ := lt (var 0) (Syn.shift e))
  have shOne : Syn.shift (one : PTm n) = one := by simp [Syn.shift, LeanProofs.IPRA.one]
  rw [shOne] at h
  refine Prf.eqTrans ?_ h
  apply congrApp
  intro i; fin_cases i <;> exact .eqRefl _


/-- An accepted positive-degree monic divisor of an accepted irreducible has the
same literal degree and lower word. Every parameter is an object term. -/
theorem irreducibleDivisor (s t h a w : PTm n)
    (aSmall : Γ ⊢[PRAAx] lt a (power (succ s) (succ t)))
    (wSmall : Γ ⊢[PRAAx] lt w (power (succ s) (succ h)))
    (irreducible : Γ ⊢[PRAAx] app irred (three (succ s) (succ h) w) ≐ one)
    (divisible : Γ ⊢[PRAAx] app divides (five (succ s) (succ t) a (succ h) w) ≐ one) :
    Γ ⊢[PRAAx] ((succ t ≐ succ h) ⋏ (a ≐ w)) := by
  let p := succ s
  have order := (divideElim _ _ _ _ _ divisible).andE₁
  have degrees : Γ ⊢[PRAAx] succ t ≐ succ h := by
    refine .orE (lt_or_eq_of_le order) ?_ Prf.hyp0
    let Δ := lt (succ t) (succ h) :: Γ
    have less : Δ ⊢[PRAAx] lt t h := (succ_monus_succ _ _).eqSymm.eqTrans Prf.hyp0
    have length : Δ ⊢[PRAAx] monus (succ h) one ≐ h := (succ_monus_succ _ _).eqTrans (monus_zero _)
    have no := irreducibleExcludes _ _ _ _ _ irreducible.wk (lt_congr (.eqRefl _) length.eqSymm less) aSmall.wk
    exact succ_ne_zero' _ (divisible.wk.eqSymm.eqTrans no)
  apply Prf.andI degrees
  refine sameDegree s (succ h) a w ?_ wSmall ?_
  · apply lt_congr (.eqRefl _) _ aSmall
    apply congrApp; intro i; fin_cases i <;> first | exact degrees | exact .eqRefl _
  · apply Prf.eqTrans _ divisible
    apply congrApp; intro i; fin_cases i <;> first | exact degrees.eqSymm | exact .eqRefl _

#print axioms irreducibleDivisor

#print axioms unitConvolution
#print axioms sameDegree
end GRHPort.EqualDegree
