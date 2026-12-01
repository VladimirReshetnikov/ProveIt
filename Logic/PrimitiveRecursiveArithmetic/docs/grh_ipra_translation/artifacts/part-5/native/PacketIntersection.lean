import ExponentDescent
namespace GRHPort.PacketIntersection
open LeanProofs.ConciseIPRA LeanProofs.IPRA
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann PacketLanguage PacketPolynomial
open LeanProofs.ConciseIPRA.PTm (app zero succ)
open LeanProofs.IPRA.PTm (num monus)
open GRHPort.Scan GRHPort.Division GRHPort.VariableWord
open GRHPort.ExponentDescent GRHPort.PowerCriterion GRHPort.RootIndicator
open scoped Fm
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
variable {n k l : Nat} {Γ : List (Fm PTm n)}
private abbrev one : PTm n := num 1
private abbrev upEnv (x : Env k n) : Env k (n+1) := fun i => Syn.shift (x i)
private theorem subPrefix {m : Nat} (σ : Env n m) (f : PR (k+1)) (i : PTm n) (x : Env k n) :
    Syn.subst σ (sumPrefix f i x) = sumPrefix f (Syn.subst σ i) (fun j => Syn.subst σ (x j)) := by
  change app _ _ = app _ _; congr 1
  funext a; exact Fin.cases rfl (fun _ => rfl) a
private theorem replShift (t : PTm (n+1)) (x : PTm n) :
    Syn.subst (Syn.repl t) (Syn.shift x) = Syn.shift x := by
  simp [Syn.shift,Syn.subst_subst]

/-- Arbitrary formulas may occur in the undischarged context. The only
    induction formula is equality of the two prefix sums. -/
theorem prefixCongr (f : PR (k+1)) (g : PR (l+1)) (X : Env k n) (Y : Env l n)
    (i : PTm n)
    (row : Prf PRAAx (Γ.map Fm.shift)
        (app f (push (Syn.var 0) (upEnv X)) ≐ app g (push (Syn.var 0) (upEnv Y)))) :
    Prf PRAAx Γ (sumPrefix f i X ≐ sumPrefix g i Y) := by
  let I : Fm PTm (n+1) := sumPrefix f (Syn.var 0) (upEnv X) ≐ sumPrefix g (Syn.var 0) (upEnv Y)
  have ind := PRA.qfInd (Γ := Γ) I (show I.QF from trivial)
  have h0 : Prf PRAAx Γ (I.subst (Syn.inst zero)) := by
    simp only [I,Fm.subst_eq,subPrefix,upEnv,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
    exact (sumZero _ _).eqTrans (sumZero _ _).eqSymm
  have hS : Prf PRAAx (I::Γ.map Fm.shift) (I.subst (Syn.repl (succ (Syn.var 0)))) := by
    simp only [I,Fm.subst_eq,subPrefix,upEnv,Syn.subst_var,Syn.repl_zero,replShift]
    exact (sumNext f _ _).eqTrans ((congrAdd (show Prf PRAAx (I::Γ.map Fm.shift) I from Prf.hyp0)
      row.wk).eqTrans (sumNext g _ _).eqSymm)
  have h := (ind h0 hS).allE i
  simpa only [I,Fm.subst_eq,subPrefix,upEnv,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h

abbrev bitSym : PR 3 := PTm.toPR (rootBit (Syn.var 1) (Syn.var 0) (Syn.var 2))
abbrev jointSym : PR 4 := PTm.toPR
  (rootBit (Syn.var 1) (Syn.var 0) (Syn.var 2) * rootBit (Syn.var 1) (Syn.var 0) (Syn.var 3))
abbrev joint (N s h t : PTm n) := sumPrefix jointSym N (three s h t)
abbrev packet (s h : PTm n) := app rootDegree (six (succ h) zero zero one (modulus s) one)

private theorem sub2 {m : Nat} (σ : Env n m) (f : PR 2) (a b : PTm n) :
    Syn.subst σ (app f (pair a b)) = app f (pair (Syn.subst σ a) (Syn.subst σ b)) := by
  change app _ _ = app _ _; congr 1; funext j
  rcases (show j=0 ∨ j=1 by omega) with h|h <;> subst j <;> rfl
private theorem subBit {m : Nat} (σ : Env n m) (s a h : PTm n) :
    Syn.subst σ (rootBit s a h) = rootBit (Syn.subst σ s) (Syn.subst σ a) (Syn.subst σ h) := by
  simp only [rootBit,eqb,LeanProofs.IPRA.one,residuePower,minusResidue,base,power,
    GRHPort.Division.R,Q,PTm.subst_num,PTm.subst_monus,PTm.subst_mul,PTm.subst_succ,
    PTm.subst_add,PTm.subst_zero,sub2]

theorem readBit (s a h : PTm n) :
    Prf PRAAx Γ (app bitSym (push a (pair s h)) ≐ rootBit s a h) := by
  have h := toPR_eq (Γ := Γ) (rootBit (Syn.var 1) (Syn.var 0) (Syn.var 2)) (push a (pair s h))
  simp only [subBit,Syn.subst_var] at h
  exact h
private theorem readJoint (s a h t : PTm n) :
    Prf PRAAx Γ (app jointSym (push a (three s h t)) ≐ rootBit s a h * rootBit s a t) := by
  have w := toPR_eq (Γ := Γ)
    (rootBit (Syn.var 1) (Syn.var 0) (Syn.var 2) * rootBit (Syn.var 1) (Syn.var 0) (Syn.var 3))
    (push a (three s h t))
  simp only [PTm.subst_mul,subBit,Syn.subst_var] at w
  exact w

private theorem jointBit (x y z : PTm n)
    (e : Prf PRAAx Γ (Fm.iff ((x ≐ one) ⋏ (y ≐ one)) (z ≐ one))) :
    Prf PRAAx Γ (eqb x one * eqb y one ≐ eqb z one) := by
  apply Prf.orE (eq_or_ne x one)
  · apply Prf.orE (eq_or_ne y one)
    · have h := Prf.impE e.andE₁.wk.wk (Prf.andI Prf.hyp1 Prf.hyp0)
      exact (congrMul (eqb_of_eq Prf.hyp1) (eqb_of_eq Prf.hyp0)).eqTrans
        ((one_mul one).eqTrans (eqb_of_eq h).eqSymm)
    · let C := neg (y ≐ one)::(x ≐ one)::Γ
      have hy : Prf PRAAx C (neg (y ≐ one)) := Prf.hyp0
      have hz : Prf PRAAx C (neg (z ≐ one)) := .impI
        (.impE hy.wk (Prf.impE e.andE₂.wk.wk.wk Prf.hyp0).andE₂)
      exact (congrMul (.eqRefl _) (eqb_of_ne hy)).eqTrans ((mul_zero _).eqTrans (eqb_of_ne hz).eqSymm)
  · let C := neg (x ≐ one)::Γ
    have hx : Prf PRAAx C (neg (x ≐ one)) := Prf.hyp0
    have hz : Prf PRAAx C (neg (z ≐ one)) := .impI
      (.impE hx.wk (Prf.impE e.andE₂.wk.wk Prf.hyp0).andE₁)
    exact (congrMul (eqb_of_ne hx) (.eqRefl _)).eqTrans ((zero_mul _).eqTrans (eqb_of_ne hz).eqSymm)

private theorem shiftMul {a b c : PTm n} (h : Prf PRAAx Γ (a ≐ b*c)) :
    Prf PRAAx (Γ.map Fm.shift) (Syn.shift a ≐ Syn.shift b * Syn.shift c) := by
  simpa only [Fm.shift,Syn.shift,Fm.subst_eq,PTm.subst_mul] using h.shift
private theorem shiftBez {a b c d e : PTm n} (h : Prf PRAAx Γ (a*b ≐ c*d+e)) :
    Prf PRAAx (Γ.map Fm.shift) (Syn.shift a * Syn.shift b ≐ Syn.shift c * Syn.shift d+Syn.shift e) := by
  simpa only [Fm.shift,Syn.shift,Fm.subst_eq,PTm.subst_mul,PTm.subst_add] using h.shift

/-- An actual object equality at every prefix (including the empty prefix).
    The exponents are the positive values h+1, t+1, z+1. -/
theorem intersectionPrefix (N s h t z u v A B : PTm n)
    (hm : Prf PRAAx Γ (succ h ≐ succ z*u)) (ht : Prf PRAAx Γ (succ t ≐ succ z*v))
    (hb : Prf PRAAx Γ (succ h*A ≐ succ t*B+succ z)) :
    Prf PRAAx Γ (joint N s h t ≐ indicatorSum N s z) := by
  apply prefixCongr jointSym bitSym (three s h t) (pair s z)
  let C := Γ.map Fm.shift
  let a : PTm (n+1) := Syn.var 0
  let b := minusResidue (modulus (Syn.shift s)) a
  have eq := bezoutRoots b _ _ _ _ _ _ _ (Syn.shift s) (shiftMul hm) (shiftMul ht) (shiftBez hb)
  have bits := jointBit _ _ _ eq
  have a1 := readJoint (Γ := C) (Syn.shift s) a (Syn.shift h) (Syn.shift t)
  have a2 := readBit (Γ := C) (Syn.shift s) a (Syn.shift z)
  have e1 : upEnv (three s h t) = three (Syn.shift s) (Syn.shift h) (Syn.shift t) := by
    funext i; rcases ((by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) i) with e|e|e <;> subst i <;> rfl
  have e2 : upEnv (pair s z) = pair (Syn.shift s) (Syn.shift z) := by
    funext i; rcases (show i=0 ∨ i=1 by omega) with e|e <;> subst i <;> rfl
  rw [e1,e2]
  exact a1.eqTrans (bits.eqTrans a2.eqSymm)

/-- Identification of the entire intersection with the earlier literal
    six-argument rootDegree, uniformly in the base and all exponents. -/
theorem intersectionPacket (s h t z u v A B : PTm n)
    (hm : Prf PRAAx Γ (succ h ≐ succ z*u)) (ht : Prf PRAAx Γ (succ t ≐ succ z*v))
    (hb : Prf PRAAx Γ (succ h*A ≐ succ t*B+succ z)) :
    Prf PRAAx Γ (joint (modulus s) s h t ≐ packet s z) :=
  (intersectionPrefix _ _ _ _ _ _ _ _ _ hm ht hb).eqTrans (cycloFirstRootSum s z).eqSymm

#print axioms prefixCongr
#print axioms intersectionPrefix
#print axioms intersectionPacket
end GRHPort.PacketIntersection
