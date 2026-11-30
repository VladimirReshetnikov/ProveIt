import ResidueWord
import OptionalRoot
namespace GRHPort.Division
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus pred)
open GRHPort.Scan
open scoped Fm
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
variable {n k : Nat} {Γ : List (Fm PTm n)} {ctx : List String} {x : Env ctx.length n}
private abbrev one : PTm n := num 1
private theorem mulOne (a : PTm n) : Prf PRAAx Γ (a * one ≐ a) := (mul_comm _ _).eqTrans (one_mul _)
private theorem maxEq {a b : PTm n} (h : Prf PRAAx Γ (le a b)) :
    Prf PRAAx Γ (app maxR (pair a b) ≐ b) := by
  refine (PRA.comp addR _ _).eqTrans <| (addRead _).eqTrans <| Prf.eqTrans ?_ (eq_add_of_le h).eqSymm
  exact congrAdd (PRA.proj 0 _) ((PRA.comp subR _ _).eqTrans ((subRead _).eqTrans (congrMonus (PRA.proj 1 _) (PRA.proj 0 _))))
private theorem maxZero (a : PTm n) : Prf PRAAx Γ (app maxR (pair a zero) ≐ a) := by
  refine (PRA.comp addR _ _).eqTrans <| (addRead _).eqTrans <| Prf.eqTrans ?_ (add_zero _)
  exact congrAdd (PRA.proj 0 _) ((PRA.comp subR _ _).eqTrans ((subRead _).eqTrans ((congrMonus (PRA.proj 1 _) (PRA.proj 0 _)).eqTrans (zero_monus _))))
private theorem pairCg (f : PR 2) {a b c d : PTm n} (h : Prf PRAAx Γ (a ≐ c)) (g : Prf PRAAx Γ (b ≐ d)) :
    Prf PRAAx Γ (app f (pair a b) ≐ app f (pair c d)) := by
  apply congrApp; intro j; rcases (show j=0 ∨ j=1 by omega) with e|e <;> subst j <;> assumption
private theorem strictDiff {a b : PTm n} (h : Prf PRAAx Γ (le (succ b) a)) :
    Prf PRAAx Γ (monus a b ≐ succ (monus a (succ b))) := by
  have e := (eq_add_of_le h).eqTrans ((succ_add _ _).eqTrans (add_succ _ _).eqSymm)
  exact (congrMonus e (.eqRefl _)).eqTrans (add_monus' _ _)
private abbrev pre (j a b : PTm n) := mxPrefix coeff j (pair a b)
private theorem subPre {m : Nat} (σ : Env n m) (j a b : PTm n) :
    Syn.subst σ (pre j a b) = pre (Syn.subst σ j) (Syn.subst σ a) (Syn.subst σ b) := by
  change app _ _ = app _ _; congr 1; funext t
  rcases ((by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) t) with e|e|e <;> subst t <;> rfl
private theorem qrYes (i a b : PTm n) (h : Prf PRAAx Γ (le (i*b) a)) :
    Prf PRAAx Γ (qrow i a b ≐ i) := (exprMul (PRA.proj 0 _)
      (topLe (exprMul (PRA.proj 0 _) (PRA.proj 2 _)) (PRA.proj 1 _) h)).eqTrans (mulOne _)
private theorem qrNo (i a b z : PTm n) (h : Prf PRAAx Γ (monus (i*b) a ≐ succ z)) :
    Prf PRAAx Γ (qrow i a b ≐ zero) := (exprMul (PRA.proj 0 _)
      (failLe (exprMul (PRA.proj 0 _) (PRA.proj 2 _)) (PRA.proj 1 _) h)).eqTrans (mul_zero _)
private abbrev Inv : Fm PTm 3 := le (pre (Syn.var 0) (Syn.var 1) (Syn.var 2)) (Syn.var 0)
private theorem preBound (j a b : PTm n) : Prf PRAAx Γ (le (pre j a b) j) := by
  have h : Prf PRAAx [] Inv := by
    apply LeanProofs.IPRA.ind Inv trivial
    · simp only [Inv, le, Fm.subst_eq, PTm.subst_monus, PTm.subst_zero, subPre, Syn.subst_var, Syn.inst_zero, Syn.inst_one, inst_two]
      exact le_congr (mxZ _ _).eqSymm (.eqRefl _) (le_refl _)
    · simp only [Inv, le, Fm.subst_eq, PTm.subst_monus, PTm.subst_zero, subPre, Syn.subst_var, Syn.repl_zero, repl_one, repl_two]
      let j : PTm 3 := Syn.var 0
      let a : PTm 3 := Syn.var 1
      let b : PTm 3 := Syn.var 2
      have ih : Prf PRAAx [Inv] (le (pre j a b) j) := Prf.hyp0
      refine .orE (zero_or_succ (monus (j*b) a)) ?_ ?_
      · have step := (mxNext _ _ _).eqTrans ((pairCg maxR (.eqRefl _) (qrYes j a b Prf.hyp0)).eqTrans (maxEq ih.wk))
        exact le_congr step.eqSymm (.eqRefl _) (le_succ_self _)
      · have step := (mxNext (Γ := (monus (j*b) a ≐ succ (pred (monus (j*b) a)))::[Inv]) _ _ _).eqTrans ((pairCg maxR (.eqRefl _) (qrNo j a b _ Prf.hyp0)).eqTrans (maxZero _))
        exact le_congr step.eqSymm (.eqRefl _) (le_trans ih.wk (le_succ_self _))
  have out := LeanProofs.IPRA.inst (Γ := Γ) h (three j a b)
  simp only [Inv, le, Fm.subst_eq, PTm.subst_monus, PTm.subst_zero, subPre, Syn.subst_var] at out
  exact out
private theorem openQ (a b : PTm n) : Prf PRAAx Γ (app quotientR (pair a (succ b)) ≐ pre (succ a) a (succ b)) := by
  apply iteS (PRA.proj 1 _)
  exact ofBound _ _ _ _ ((exprAdd (PRA.proj 0 _) (numRead 1 _)).eqTrans (succ_eq_add_one _).eqSymm)
abbrev Q (a b : PTm n) := app quotientR (pair a b)
abbrev R (a b : PTm n) := monus a (Q a b * b)

private theorem accept (i a b : PTm n) (h : Prf PRAAx Γ (le (i*b) a)) :
    Prf PRAAx Γ (pre (succ i) a b ≐ i) :=
  (mxNext _ _ _).eqTrans ((pairCg maxR (.eqRefl _) (qrYes i a b h)).eqTrans (maxEq (preBound _ _ _)))

private theorem reject (i a b z : PTm n) (h : Prf PRAAx Γ (monus (i*b) a ≐ succ z)) :
    Prf PRAAx Γ (pre (succ i) a b ≐ pre i a b) :=
  (mxNext _ _ _).eqTrans ((pairCg maxR (.eqRefl _) (qrNo i a b z h)).eqTrans (maxZero _))

private theorem positiveDifference {a b : PTm n} (h : Prf PRAAx Γ (monus a b ≐ succ (pred (monus a b)))) :
    Prf PRAAx Γ (le (succ b) a) := by
  refine .orE (le_total a b) ?_ ?_
  · exact succ_ne_zero' _ (h.wk.eqSymm.eqTrans Prf.hyp0)
  · have eq := (eq_add_of_le (show Prf PRAAx (le b a :: Γ) (le b a) from Prf.hyp0)).eqTrans (congrAdd (.eqRefl _) h.wk)
    exact le_of_eq_add (eq.eqTrans ((add_succ _ _).eqTrans (succ_add _ _).eqSymm))

private abbrev Fit : Fm PTm 3 := le (pre (Syn.var 0) (Syn.var 1) (Syn.var 2) * Syn.var 2) (Syn.var 1)

private theorem fits (i a b : PTm n) : Prf PRAAx Γ (le (pre i a b * b) a) := by
  have all : Prf PRAAx [] Fit := by
    apply LeanProofs.IPRA.ind Fit trivial
    · simp only [Fit, le, Fm.subst_eq, PTm.subst_monus, PTm.subst_zero, PTm.subst_mul, subPre, Syn.subst_var, Syn.inst_zero, Syn.inst_one, inst_two]
      exact le_congr ((congrMul (mxZ _ _) (.eqRefl _)).eqTrans (zero_mul _)).eqSymm (.eqRefl _) (zero_le _)
    · simp only [Fit, le, Fm.subst_eq, PTm.subst_monus, PTm.subst_zero, PTm.subst_mul, subPre, Syn.subst_var, Syn.repl_zero, repl_one, repl_two]
      let j : PTm 3 := Syn.var 0
      let u : PTm 3 := Syn.var 1
      let v : PTm 3 := Syn.var 2
      refine .orE (zero_or_succ (monus (j*v) u)) ?_ ?_
      · exact le_congr (congrMul (accept _ _ _ Prf.hyp0) (.eqRefl _)).eqSymm (.eqRefl _) Prf.hyp0
      · exact le_congr (congrMul (reject _ _ _ _ Prf.hyp0) (.eqRefl _)).eqSymm (.eqRefl _) Prf.hyp1
  have out := LeanProofs.IPRA.inst (Γ := Γ) all (three i a b)
  simp only [Fit, le, Fm.subst_eq, PTm.subst_monus, PTm.subst_zero, PTm.subst_mul, subPre, Syn.subst_var] at out
  exact out

private abbrev limit (i a b : PTm n) : Fm PTm n :=
    (pre (succ i) a b ≐ i) ⋎ le (succ a) (succ (pre (succ i) a b) * b)
private abbrev Boundary : Fm PTm 3 := limit (Syn.var 0) (Syn.var 1) (Syn.var 2)

private theorem beyond (i a b : PTm n) : Prf PRAAx Γ (limit i a b) := by
  have all : Prf PRAAx [] Boundary := by
    apply LeanProofs.IPRA.ind Boundary (show Boundary.QF from ⟨trivial,trivial⟩)
    · simp only [Boundary, limit, le, Fm.subst_or, Fm.subst_eq, PTm.subst_monus, PTm.subst_zero, PTm.subst_succ, PTm.subst_mul, subPre, Syn.subst_var, Syn.inst_zero, Syn.inst_one, inst_two]
      exact .orI₁ (accept _ _ _ (le_congr (zero_mul _).eqSymm (.eqRefl _) (zero_le _)))
    · simp only [Boundary, limit, le, Fm.subst_or, Fm.subst_eq, PTm.subst_monus, PTm.subst_zero, PTm.subst_succ, PTm.subst_mul, subPre, Syn.subst_var, Syn.repl_zero, repl_one, repl_two]
      let j : PTm 3 := Syn.var 0
      let u : PTm 3 := Syn.var 1
      let v : PTm 3 := Syn.var 2
      have old : Prf PRAAx [Boundary] (limit j u v) := Prf.hyp0
      refine .orE (zero_or_succ (monus (succ j*v) u)) ?_ ?_
      · exact .orI₁ (accept _ _ _ Prf.hyp0)
      · have keep := reject (Γ := _::[Boundary]) (succ j) u v (pred (monus (succ j*v) u)) Prf.hyp0
        have bound := positiveDifference (Γ := _::[Boundary]) (a := succ j*v) (b := u) Prf.hyp0
        apply Prf.orI₂
        apply le_congr (.eqRefl _) (congrMul (congrSucc keep) (.eqRefl _)).eqSymm
        refine .orE old.wk ?_ Prf.hyp0
        exact le_congr (.eqRefl _) (congrMul (congrSucc Prf.hyp0) (.eqRefl _)).eqSymm bound.wk
  have out := LeanProofs.IPRA.inst (Γ := Γ) all (three i a b)
  simp only [Boundary, limit, le, Fm.subst_or, Fm.subst_eq, PTm.subst_monus, PTm.subst_zero, PTm.subst_succ, PTm.subst_mul, subPre, Syn.subst_var] at out
  exact out

private theorem sle {a b : PTm n} (h : Prf PRAAx Γ (le a b)) : Prf PRAAx Γ (le (succ a) (succ b)) :=
  (succ_monus_succ a b).eqTrans h

/-- The two bounding inequalities for the packet's exhaustive quotient scan. -/
theorem quotientBounds (a s : PTm n) : Prf PRAAx Γ
    ((le (Q a (succ s) * succ s) a) ⋏ (le (succ a) (succ (Q a (succ s)) * succ s))) := by
  have front := openQ (Γ := Γ) a s
  apply Prf.andI
  · exact le_congr (congrMul front (.eqRefl _)).eqSymm (.eqRefl _) (fits _ _ _)
  · apply le_congr (.eqRefl _) (congrMul (congrSucc front) (.eqRefl _)).eqSymm
    refine .orE (beyond a a (succ s)) ?_ Prf.hyp0
    apply le_congr (.eqRefl _) (congrMul (congrSucc Prf.hyp0) (.eqRefl _)).eqSymm
    exact le_congr (mulOne _ ) (.eqRefl _) (mul_le_mul_left _ (sle (zero_le s)))

/-- The original remainder reconstructs its input and lies in [0,b). -/
theorem euclidean (a s : PTm n) : Prf PRAAx Γ
    ((a ≐ Q a (succ s) * succ s + R a (succ s)) ⋏ (le (succ (R a (succ s))) (succ s))) := by
  let b := succ s
  let q := Q a b
  let r := R a b
  have lo := (quotientBounds (Γ := Γ) a s).andE₁
  have hi := (quotientBounds (Γ := Γ) a s).andE₂
  have eq := eq_add_of_le lo
  apply Prf.andI eq
  apply le_of_add_le_add_right (c := q*b)
  exact le_congr ((congrSucc eq).eqTrans ((add_succ _ _).eqSymm.eqTrans (add_comm _ _)))
    ((succ_mul _ _).eqTrans (add_comm _ _)) hi

private theorem impossible {x : PTm n} (h : Prf PRAAx Γ (le (succ x) x)) (z : Fm PTm n) : Prf PRAAx Γ z :=
  succ_ne_zero' z (((congrMonus (succ_eq_add_one _) (.eqRefl _)).eqTrans (add_monus' _ _)).eqSymm.eqTrans h)

private theorem quotientLe {a b c d : PTm n} (lo : Prf PRAAx Γ (le (c*b) a))
    (hi : Prf PRAAx Γ (le (succ a) (succ d*b))) : Prf PRAAx Γ (le c d) := by
  refine .orE (zero_or_succ (monus c d)) Prf.hyp0 ?_
  exact impossible (le_trans hi.wk (le_trans (mul_le_mul_right b (positiveDifference Prf.hyp0)) lo.wk)) _

/-- Uniqueness of a supplied quotient and remainder for arbitrary object terms. -/
theorem divideWitness (a s c r : PTm n) (eq : Prf PRAAx Γ (a ≐ c*succ s + r))
    (small : Prf PRAAx Γ (le (succ r) (succ s))) :
    Prf PRAAx Γ ((Q a (succ s) ≐ c) ⋏ (R a (succ s) ≐ r)) := by
  have bounds := quotientBounds (Γ := Γ) a s
  have lo : Prf PRAAx Γ (le (c * succ s) a) := le_of_eq_add eq
  have hi : Prf PRAAx Γ (le (succ a) (succ c * succ s)) :=
    le_congr ((congrSucc eq).eqTrans (add_succ _ _).eqSymm).eqSymm (succ_mul _ _).eqSymm
      (add_le_add_left (c*succ s) small)
  have cq := le_antisymm (quotientLe bounds.andE₁ hi) (quotientLe lo bounds.andE₂)
  exact .andI cq ((congrMonus eq (congrMul cq (.eqRefl _))).eqTrans (add_monus' _ _))

/-- Evaluate a division witness when the denominator is an arbitrary term.
The bound on the remainder supplies positivity even when the term is a power. -/
theorem witness (a b c r : PTm n) (eq : Prf PRAAx Γ (a ≐ c*b + r))
    (small : Prf PRAAx Γ (le (succ r) b)) :
    Prf PRAAx Γ ((Q a b ≐ c) ⋏ (R a b ≐ r)) := by
  refine .orE (zero_or_succ b) ?_ ?_
  · have bad : Prf PRAAx ((b ≐ zero)::Γ) (le (succ zero) zero) := le_congr (.eqRefl _) Prf.hyp0 (le_trans (sle (zero_le r)) small.wk)
    exact impossible bad _
  · let e := b ≐ succ (pred b)
    have bEq : Prf PRAAx (e::Γ) e := Prf.hyp0
    have qEq := pairCg quotientR (Prf.eqRefl a) bEq
    have proof := divideWitness (Γ := e::Γ) a (pred b) c r
      (eq.wk.eqTrans (congrAdd (congrMul (.eqRefl _) bEq) (.eqRefl _))) (le_congr (.eqRefl _) bEq small.wk)
    exact .andI (qEq.eqTrans proof.andE₁) ((congrMonus (.eqRefl _) (congrMul qEq bEq)).eqTrans proof.andE₂)

theorem remainderRead {u v : E ctx} {a b : PTm n} (hu : reads (Γ := Γ) u x a)
    (hv : reads (Γ := Γ) v x b) : reads (Γ := Γ) (modE u v) x (R a b) :=
  exprSub hu (exprMul (call2 quotientR hu hv) hv)

/-- Decode any base-b digit using a mixed-radix decomposition with bounded
low and central blocks. This theorem operates on the packet compiler's digitE. -/
theorem digitWitness {w b j : E ctx} {W B J : PTm n} (hi digit lo : PTm n)
    (hw : reads (Γ := Γ) w x W) (hb : reads (Γ := Γ) b x B) (hj : reads (Γ := Γ) j x J)
    (decomp : Prf PRAAx Γ (W ≐ (hi*B + digit) * power B J + lo))
    (low : Prf PRAAx Γ (le (succ lo) (power B J))) (mid : Prf PRAAx Γ (le (succ digit) B)) :
    reads (Γ := Γ) (digitE w b j) x digit := by
  have outer := witness W (power B J) (hi*B+digit) lo decomp low
  have inner := witness (hi*B+digit) B hi digit (.eqRefl _) mid
  exact (remainderRead ((call2 quotientR hw (call2 powR hb hj)).eqTrans outer.andE₁) hb).eqTrans inner.andE₂

theorem divideZero (a : PTm n) : Prf PRAAx Γ ((Q a zero ≐ zero) ⋏ (R a zero ≐ a)) := by
  have q : Prf PRAAx Γ (Q a zero ≐ zero) := iteZ (PRA.proj 1 _) (numRead 0 _)
  exact .andI q ((congrMonus (.eqRefl _) (mul_zero _)).eqTrans (monus_zero _))

#print axioms witness
#print axioms digitWitness
#print axioms divideZero
#print axioms quotientBounds
#print axioms euclidean
#print axioms divideWitness
end GRHPort.Division
