import ExponentDescent
namespace GRHPort.GeometricFilter
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus)
open GRHPort.Scan GRHPort.Division GRHPort.VariableWord GRHPort.ExponentDescent
open scoped Fm
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
variable {n : Nat} {Γ : List (Fm PTm n)}
private abbrev one : PTm n := num 1
private abbrev summand : PR 2 := binary powR (.proj 1) (.proj 0)
abbrev geom (y j : PTm n) := sumPrefix summand j (fun _ : Fin 1 => y)

private theorem row (y j : PTm n) :
    Prf PRAAx Γ (app summand (push j (fun _ : Fin 1 => y)) ≐ power y j) := by
  refine (PRA.comp powR _ _).eqTrans (congrApp _ ?_)
  intro t
  rcases (show t=0 ∨ t=1 by omega) with h|h <;> subst t <;> exact PRA.proj _ _

theorem geomZero (y : PTm n) : Prf PRAAx Γ (geom y zero ≐ zero) := sumZero _ _
theorem geomNext (y j : PTm n) : Prf PRAAx Γ (geom y (succ j) ≐ geom y j + power y j) :=
  (sumNext _ _ _).eqTrans (congrAdd (.eqRefl _) (row y j))

private theorem sub2 {m : Nat} (σ : Env n m) (f : PR 2) (a b : PTm n) :
    Syn.subst σ (app f (pair a b)) = app f (pair (Syn.subst σ a) (Syn.subst σ b)) := by
  change app _ _ = app _ _; congr 1; funext i
  rcases (show i=0 ∨ i=1 by omega) with h|h <;> subst i <;> rfl

private theorem subPower {m : Nat} (σ : Env n m) (y j : PTm n) :
    Syn.subst σ (power y j) = power (Syn.subst σ y) (Syn.subst σ j) := sub2 _ _ _ _

private theorem subGeom {m : Nat} (σ : Env n m) (y j : PTm n) :
    Syn.subst σ (geom y j) = geom (Syn.subst σ y) (Syn.subst σ j) := by
  change app _ _ = app _ _; congr 1; funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem swapTail (a b c : PTm n) :
    Prf PRAAx Γ ((a+b)+c ≐ (a+c)+b) :=
  (add_assoc _ _ _).eqTrans ((congrAdd (.eqRefl _) (add_comm _ _)).eqTrans
    (add_assoc _ _ _).eqSymm)

private abbrev Inv : Fm PTm 2 :=
  let j : PTm 2 := Syn.var 0
  let y : PTm 2 := Syn.var 1
  y * geom y j + one ≐ geom y j + power y j

/-- Exact integer telescoping for the very power used in the packet. -/
theorem geometricIdentity (y j : PTm n) :
    Prf PRAAx Γ (y*geom y j+one ≐ geom y j+power y j) := by
  have full : Prf PRAAx [] Inv := by
    apply LeanProofs.IPRA.ind Inv trivial
    · simp only [Inv,Fm.subst_eq,PTm.subst_add,PTm.subst_mul,subGeom,subPower,one,
        PTm.subst_num,Syn.subst_var,Syn.inst_zero,Syn.inst_one]
      let b : PTm 1 := Syn.var 0
      exact (congrAdd ((congrMul (.eqRefl b) (geomZero b)).eqTrans (mul_zero _)) (.eqRefl _)).eqTrans
        (congrAdd (geomZero b) (powerZ b)).eqSymm
    · simp only [Inv,Fm.subst_eq,PTm.subst_add,PTm.subst_mul,subGeom,subPower,one,
        PTm.subst_num,Syn.subst_var,Syn.repl_zero,repl_one]
      let j : PTm 2 := Syn.var 0
      let y : PTm 2 := Syn.var 1
      let J := geom y j
      let P := power y j
      have ih : Prf PRAAx [Inv] (y*J+one ≐ J+P) := Prf.hyp0
      have product := (congrMul (Prf.eqRefl y) (geomNext (Γ := [Inv]) y j)).eqTrans (mul_add y J P)
      exact (congrAdd product (.eqRefl _)).eqTrans <| (swapTail (y*J) (y*P) one).eqTrans <|
        (congrAdd ih (mul_comm y P)).eqTrans (congrAdd (geomNext y j) (powNext y j)).eqSymm
  have out := LeanProofs.IPRA.inst (Γ := Γ) full (pair j y)
  simp only [Inv,Fm.subst_eq,PTm.subst_add,PTm.subst_mul,subGeom,subPower,one,
    PTm.subst_num,Syn.subst_var] at out
  exact out


private abbrev NatOneInv : Fm PTm 1 :=
  let j : PTm 1 := Syn.var 0
  (power one j ≐ one) ⋏ (geom one j ≐ j)

/-- At the literal natural unit the geometric prefix equals its length exactly. -/
theorem geometricOneNat (j : PTm n) : Prf PRAAx Γ (geom one j ≐ j) := by
  have full : Prf PRAAx [] NatOneInv := by
    apply LeanProofs.IPRA.ind NatOneInv (show NatOneInv.QF from ⟨trivial,trivial⟩)
    · simp only [NatOneInv,Fm.subst_and,Fm.subst_eq,subGeom,subPower,one,PTm.subst_num,
        Syn.subst_var,Syn.inst_zero]
      exact .andI (powerZ _) (geomZero _)
    · simp only [NatOneInv,Fm.subst_and,Fm.subst_eq,subGeom,subPower,one,PTm.subst_num,
        Syn.subst_var,Syn.repl_zero]
      let j : PTm 1 := Syn.var 0
      have hyp : Prf PRAAx [NatOneInv] NatOneInv := Prf.hyp0
      exact .andI ((powNext one j).eqTrans ((congrMul hyp.andE₁ (.eqRefl one)).eqTrans (one_mul _)))
        ((geomNext one j).eqTrans ((congrAdd hyp.andE₂ hyp.andE₁).eqTrans (succ_eq_add_one j).eqSymm))
  have out := LeanProofs.IPRA.inst (Γ := Γ) full (fun _ : Fin 1 => j)
  simp only [NatOneInv,Fm.subst_and,Fm.subst_eq,subGeom,subPower,one,PTm.subst_num,
    Syn.subst_var] at out
  exact out.andE₂

private theorem remSmall (a b : PTm n) (lt : Prf PRAAx Γ (le (succ a) b)) :
    Prf PRAAx Γ (R a b ≐ a) :=
  (witness a b zero a ((zero_add _).eqSymm.eqTrans (congrAdd (zero_mul _).eqSymm (.eqRefl _))) lt).andE₂

private theorem remZero (s : PTm n) : Prf PRAAx Γ (R zero (succ s) ≐ zero) :=
  remSmall _ _ ((succ_monus_succ _ _).eqTrans (zero_le _))

private theorem plusMultiple (k a s : PTm n) :
    Prf PRAAx Γ (R (k*succ s+a) (succ s) ≐ R a (succ s)) := by
  let p := succ s
  have eu := euclidean (Γ := Γ) a s
  have eq := (congrAdd (Prf.eqRefl (k*p)) eu.andE₁).eqTrans
    ((add_assoc _ _ _).eqSymm.eqTrans (congrAdd (add_mul _ _ _).eqSymm (.eqRefl _)))
  exact (divideWitness _ s (k+Q a p) (R a p) eq eu.andE₂).andE₂

private theorem addReduce (a b s : PTm n) :
    Prf PRAAx Γ (R (a+b) (succ s) ≐ R (R a (succ s)+b) (succ s)) := by
  have eu := euclidean (Γ := Γ) a s
  exact (cgR ((congrAdd eu.andE₁ (.eqRefl b)).eqTrans (add_assoc _ _ _)) (.eqRefl _)).eqTrans
    (plusMultiple _ _ _)

private theorem addTransportRight (a b c s : PTm n)
    (h : Prf PRAAx Γ (R b (succ s) ≐ R c (succ s))) :
    Prf PRAAx Γ (R (a+b) (succ s) ≐ R (a+c) (succ s)) :=
  (cgR (add_comm _ _) (.eqRefl _)).eqTrans <| (addReduce b a s).eqTrans <|
    (cgR (congrAdd h (.eqRefl _)) (.eqRefl _)).eqTrans <|
    (addReduce c a s).eqSymm.eqTrans <| cgR (add_comm _ _) (.eqRefl _)

private theorem subRem {m : Nat} (σ : Env n m) (a b : PTm n) :
    Syn.subst σ (R a b) = R (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [GRHPort.Division.R,Q,PTm.subst_monus,PTm.subst_mul,sub2]

private theorem oneRoot (y j s : PTm n) (h : Prf PRAAx Γ (R y (modulus s) ≐ one)) :
    Prf PRAAx Γ (root y j s) := by
  have first : Prf PRAAx Γ (root y one s) :=
    (cgR ((powNext y zero).eqTrans ((congrMul (powerZ _) (.eqRefl _)).eqTrans (one_mul _))) (.eqRefl _)).eqTrans h
  exact (expCongr y s (one_mul j).eqSymm).eqTrans (rootMultiple y one j s first)

private abbrev UnitInv : Fm PTm 3 :=
  let j : PTm 3 := Syn.var 0
  let y : PTm 3 := Syn.var 1
  let s : PTm 3 := Syn.var 2
  (R y (modulus s) ≐ one) ⟶ (R (geom y j) (modulus s) ≐ R j (modulus s))

/-- A residue-one base contributes the full length modulo the actual packet modulus. -/
theorem geometricAtOne (y j s : PTm n) (h : Prf PRAAx Γ (R y (modulus s) ≐ one)) :
    Prf PRAAx Γ (R (geom y j) (modulus s) ≐ R j (modulus s)) := by
  have full : Prf PRAAx [] UnitInv := by
    apply LeanProofs.IPRA.ind UnitInv (show UnitInv.QF from ⟨trivial,trivial⟩)
    · simp only [UnitInv,Fm.subst_imp,Fm.subst_eq,subRem,subGeom,one,
        PTm.subst_num,modulus,PTm.subst_succ,Syn.subst_var,Syn.inst_zero,Syn.inst_one,inst_two]
      exact .impI (cgR (geomZero _) (.eqRefl _))
    · simp only [UnitInv,Fm.subst_imp,Fm.subst_eq,subRem,subGeom,one,modulus,PTm.subst_succ,
        PTm.subst_num,Syn.subst_var,Syn.repl_zero,repl_one,repl_two]
      let j : PTm 3 := Syn.var 0
      let y : PTm 3 := Syn.var 1
      let s : PTm 3 := Syn.var 2
      let p := modulus s
      let J := geom y j
      let P := power y j
      let H := R y p ≐ one
      have hyp : Prf PRAAx (H::[UnitInv]) H := Prf.hyp0
      have ih : Prf PRAAx (H::[UnitInv]) (R J p ≐ R j p) := .impE Prf.hyp1 hyp
      have oneEq := remSmall (Γ := H::[UnitInv]) one p
        ((succ_monus_succ _ _).eqTrans ((succ_monus_succ _ _).eqTrans (zero_le _)))
      have rowEq := (oneRoot y j s hyp).eqTrans oneEq.eqSymm
      exact .impI ((cgR (geomNext y j) (.eqRefl _)).eqTrans <|
        (addTransportRight J P one (succ s) rowEq).eqTrans <|
        (addReduce J one (succ s)).eqTrans <|
        (cgR (congrAdd ih (.eqRefl _)) (.eqRefl _)).eqTrans <|
        (addReduce j one (succ s)).eqSymm.eqTrans (cgR (succ_eq_add_one j).eqSymm (.eqRefl _)))
  have out := LeanProofs.IPRA.inst (Γ := Γ) full (three j y s)
  simp only [UnitInv,Fm.subst_imp,Fm.subst_eq,subRem,subGeom,one,
    PTm.subst_num,modulus,PTm.subst_succ,Syn.subst_var] at out
  exact .impE out h

/-- If y=z+1, the exact difference times the sum is one less than the power. -/
theorem geometricDifference (z j : PTm n) :
    Prf PRAAx Γ (z*geom (succ z) j + one ≐ power (succ z) j) := by
  let J := geom (succ z) j
  have eq : Prf PRAAx Γ (J+(z*J+one) ≐ (succ z)*J+one) :=
    (add_assoc _ _ _).eqSymm.eqTrans
      (congrAdd ((add_comm _ _).eqTrans (succ_mul _ _).eqSymm) (.eqRefl _))
  exact add_left_cancel (eq.eqTrans (geometricIdentity _ _))

/-- A t-th root with any supplied inverse of y-1 has zero geometric sum. -/
theorem geometricOffOne (z t s w : PTm n)
    (hpow : Prf PRAAx Γ (root (succ z) t s))
    (hinv : Prf PRAAx Γ (R (z*w) (modulus s) ≐ one)) :
    Prf PRAAx Γ (R (geom (succ z) t) (modulus s) ≐ zero) := by
  let J := geom (succ z) t
  let P := power (succ z) t
  let p := modulus s
  let q := Q P p
  have eu := (euclidean (Γ := Γ) P (succ s)).andE₁
  have eq : Prf PRAAx Γ (z*J+one ≐ q*p+one) :=
    (geometricDifference z t).eqTrans (eu.eqTrans (congrAdd (.eqRefl _) hpow))
  have multiple := add_right_cancel eq
  have asZero : Prf PRAAx Γ (R (z*J) p ≐ zero) :=
    (witness (z*J) p q zero (multiple.eqTrans (add_zero _).eqSymm)
      ((succ_monus_succ _ _).eqTrans (zero_le _))).andE₂
  have sw : Prf PRAAx Γ ((z*w)*J ≐ (z*J)*w) :=
    (mul_assoc _ _ _).eqTrans ((congrMul (.eqRefl _) (mul_comm _ _)).eqTrans (mul_assoc _ _ _).eqSymm)
  exact (cgR (one_mul J).eqSymm (.eqRefl _)).eqTrans <|
    (cgR (congrMul hinv.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans <|
    (mulReduce (z*w) J (succ s)).eqSymm.eqTrans <| (cgR sw (.eqRefl _)).eqTrans <|
    (mulReduce (z*J) w (succ s)).eqTrans <|
    (cgR ((congrMul asZero (.eqRefl _)).eqTrans (zero_mul _)) (.eqRefl _)).eqTrans (remZero _)

#print axioms geometricIdentity
#print axioms geometricOneNat
#print axioms geometricAtOne
#print axioms geometricDifference
#print axioms geometricOffOne
end GRHPort.GeometricFilter
