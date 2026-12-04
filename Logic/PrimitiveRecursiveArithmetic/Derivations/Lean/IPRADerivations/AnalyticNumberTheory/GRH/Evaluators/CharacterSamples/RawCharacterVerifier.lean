import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.RawExponentTableProgram
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Arithmetic.CharacterExponentValidity
import IPRADerivations.Foundations.BoundedSyntax
import IPRADerivations.AnalyticNumberTheory.Sieve.QuadraticForms.SievePairSum

/-!
# Primitive-recursive recognition of nonprincipal exponent vectors

The checker tests the identity, the unit support, multiplication and the
existence of a nontrivial digit. Each comparison uses integer operations.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterVerifier

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bounded_reflection)
open LeanProofs.IPRA.Foundations.BoundedFormulas (subst_up_shift')
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open RawExponentTableProgram (rawDigit read_rawDigit subst_rawDigit)
open CharacterExponentValidity (Valid digitMul)
open StandardArithmetic (eval_add eval_mul eval_monus eval_zero eval_rem eval_var eval_shift holds_lt)
open StandardEuclideanReading (eval_eqb eval_gcd)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The arithmetic vector determined by the radix code. -/
def digits (raw h i : ℕ) : ℕ := (raw/(h+1)^i)%(h+1)

theorem digits_le (raw h i : ℕ) : digits raw h i ≤ h :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))

/-- The bit that tests whether a digit represents a nonzero character value. -/
def nonzeroT (a : PTm n) : PTm n := monus one (eqb a zero)

/-- Multiply exponent digits, preserving the zero code at a nonunit. -/
def digitMulT (h a b : PTm n) : PTm n :=
  nonzeroT a*nonzeroT b*(one+rem (monus a one+monus b one) h)

private theorem read_nonzeroT (a : PTm n) (e : Fin n → ℕ) :
    termValue (nonzeroT a) e = if termValue a e = 0 then 0 else 1 := by
  rw [nonzeroT,eval_monus,eval_eqb,eval_zero,show termValue (one : PTm n) e = 1 from rfl]
  split <;> rfl

private theorem read_digitMulT (h a b : PTm n) (e : Fin n → ℕ) (hh : 0 < termValue h e) :
    termValue (digitMulT h a b) e = digitMul (termValue h e) (termValue a e) (termValue b e) := by
  unfold digitMulT digitMul
  simp only [eval_mul,eval_add,eval_rem _ _ _ hh,eval_monus,read_nonzeroT]
  have hOne : termValue (one : PTm n) e = 1 := rfl
  rw [hOne]
  by_cases ha : termValue a e = 0 <;> by_cases hb : termValue b e = 0 <;> simp [ha,hb]

/-- The test at the representative of the identity. -/
def identitySyntax (raw q h : PTm n) : BFm n :=
  .eq (rawDigit raw h (rem one q)) one

/-- The unit-support test at the bound residue variable. -/
def supportSyntax (raw q h : PTm n) : BFm (n+1) :=
  .eq (nonzeroT (rawDigit (Syn.shift raw) (Syn.shift h) (var 0)))
    (eqb (gcd (var 0) (Syn.shift q)) one)

/-- The multiplication test at the two bound residue variables. -/
def productSyntax (raw q h : PTm n) : BFm (n+2) :=
  let up := fun t : PTm n => Syn.shift (Syn.shift t)
  let f := rawDigit (up raw) (up h)
  .eq (f (rem (var 1*var 0) (up q))) (digitMulT (up h) (f (var 1)) (f (var 0)))

/-- The nonprincipal witness test at the bound residue variable. -/
def nonprincipalSyntax (raw h : PTm n) : BFm (n+1) :=
  .lt one (rawDigit (Syn.shift raw) (Syn.shift h) (var 0))

/-- The exact integer tests used to decide whether a vector is retained. -/
def validitySyntax (raw q h : PTm n) : BFm n :=
  .and (identitySyntax raw q h)
    (.and (.all q (supportSyntax raw q h))
      (.and (.all q (.all (Syn.shift q) (productSyntax raw q h)))
        (.ex q (nonprincipalSyntax raw h))))

/-- Substitution in the finite character tests commutes with the residue binders. -/
theorem validitySyntax_subst {m : ℕ} (raw q h : PTm n) (σ : Fin n → PTm m) :
    (validitySyntax raw q h).subst σ =
      validitySyntax (Syn.subst σ raw) (Syn.subst σ q) (Syn.subst σ h) := by
  have h₁ : Syn.up (Syn.up σ) (1 : Fin (n+1+1)) = var 1 := rfl
  simp only [validitySyntax,identitySyntax,supportSyntax,productSyntax,nonprincipalSyntax,
    nonzeroT,digitMulT,BFm.subst,BFm.lt,BFm.le,subst_rawDigit,subst_ap2,subst_eqb,
    subst_gcd',PTm.subst_mul,PTm.subst_add,PTm.subst_monus,ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero,Syn.subst_var,Syn.up_zero,h₁,subst_up_shift']

/-- The bounded primitive-recursive character recognition program. -/
def validityBit (raw q h : PTm n) : PTm n := bit (validitySyntax raw q h) var

theorem validity_verify (raw q h : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (validityBit raw q h ≐ one) (formula (validitySyntax raw q h)) := by
  simpa only [validityBit,Fm.subst_id] using
    bounded_reflection (Γ := Γ) (validitySyntax raw q h) var

private theorem holds_all (q : PTm n) (A : BFm (n+1)) (e : Fin n → ℕ) :
    naturalTerms.Holds (formula (.all q A)) e ↔
      ∀ i < termValue q e, naturalTerms.Holds (formula A) (Fin.cases i e) := by
  change (∀ i, naturalTerms.Holds (lt (var 0) (Syn.shift q)) (Fin.cases i e) →
    naturalTerms.Holds (formula A) (Fin.cases i e)) ↔ _
  simp only [holds_lt,eval_var,eval_shift,Fin.cases_zero]

private theorem holds_ex (q : PTm n) (A : BFm (n+1)) (e : Fin n → ℕ) :
    naturalTerms.Holds (formula (.ex q A)) e ↔
      ∃ i < termValue q e, naturalTerms.Holds (formula A) (Fin.cases i e) := by
  change (∃ i, naturalTerms.Holds (lt (var 0) (Syn.shift q)) (Fin.cases i e) ∧
    naturalTerms.Holds (formula A) (Fin.cases i e)) ↔ _
  simp only [holds_lt,eval_var,eval_shift,Fin.cases_zero]

private theorem holds_identity (raw q h : PTm n) (e : Fin n → ℕ) (hq : 0 < termValue q e) :
    naturalTerms.Holds (formula (identitySyntax raw q h)) e ↔
      digits (termValue raw e) (termValue h e) (1%termValue q e) = 1 := by
  change termValue (rawDigit raw h (rem one q)) e = termValue (one : PTm n) e ↔ _
  rw [read_rawDigit,eval_rem _ _ _ hq,show termValue (one : PTm n) e = 1 from rfl]
  exact Iff.rfl

private theorem holds_support (raw q h : PTm n) (e : Fin n → ℕ) (hq : 0 < termValue q e) (i : ℕ) :
    naturalTerms.Holds (formula (supportSyntax raw q h)) (Fin.cases i e) ↔
      (0 < digits (termValue raw e) (termValue h e) i ↔ i.Coprime (termValue q e)) := by
  let v : Fin (n+1) → ℕ := Fin.cases i e
  change termValue (nonzeroT (rawDigit (Syn.shift raw) (Syn.shift h) (var 0))) v =
    termValue (eqb (gcd (var 0) (Syn.shift q)) one) v ↔ _
  have hq' : 0 < termValue (Syn.shift q) v := by simpa only [v,eval_shift] using hq
  rw [read_nonzeroT,read_rawDigit,eval_eqb,eval_gcd _ _ _ hq',
    show termValue (one : PTm (n+1)) v = 1 from rfl]
  simp only [v,eval_shift,eval_var,Fin.cases_zero]
  let d := digits (termValue raw e) (termValue h e) i
  change ((if d = 0 then 0 else 1) = (if i.gcd (termValue q e) = 1 then 1 else 0)) ↔
    (0 < d ↔ i.Coprime (termValue q e))
  by_cases hd : d = 0 <;> by_cases hc : i.gcd (termValue q e) = 1 <;>
    simp [hd,hc,Nat.Coprime,Nat.pos_iff_ne_zero]

private theorem holds_product (raw q h : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hh : 0 < termValue h e) (i j : ℕ) :
    naturalTerms.Holds (formula (productSyntax raw q h)) (Fin.cases j (Fin.cases i e)) ↔
      digits (termValue raw e) (termValue h e) ((i*j)%termValue q e) =
        digitMul (termValue h e) (digits (termValue raw e) (termValue h e) i)
          (digits (termValue raw e) (termValue h e) j) := by
  let up := fun t : PTm n => Syn.shift (Syn.shift t)
  let v : Fin (n+2) → ℕ := Fin.cases j (Fin.cases i e)
  let f := rawDigit (up raw) (up h)
  change termValue (f (rem (var 1*var 0) (up q))) v =
    termValue (digitMulT (up h) (f (var 1)) (f (var 0))) v ↔ _
  have hq' : 0 < termValue (up q) v := by simpa only [v,up,eval_shift] using hq
  have hh' : 0 < termValue (up h) v := by simpa only [v,up,eval_shift] using hh
  rw [read_digitMulT _ _ _ _ hh']
  simp only [f,read_rawDigit,eval_rem _ _ _ hq',eval_mul,v,up,eval_shift,eval_var,Fin.cases_zero]
  rfl

private theorem holds_blt (a b : PTm n) (e : Fin n → ℕ) :
    naturalTerms.Holds (formula (.lt a b)) e ↔ termValue a e < termValue b e :=
  holds_lt a b e

private theorem holds_nonprincipal (raw h : PTm n) (e : Fin n → ℕ) (i : ℕ) :
    naturalTerms.Holds (formula (nonprincipalSyntax raw h)) (Fin.cases i e) ↔
      1 < digits (termValue raw e) (termValue h e) i := by
  rw [nonprincipalSyntax,holds_blt,read_rawDigit,eval_shift,eval_shift,
    show termValue (one : PTm (n+1)) (Fin.cases i e) = 1 from rfl]
  rfl

private theorem holds_and (A B : BFm n) (e : Fin n → ℕ) :
    naturalTerms.Holds (formula (.and A B)) e ↔
      naturalTerms.Holds (formula A) e ∧ naturalTerms.Holds (formula B) e :=
  Iff.rfl

set_option maxHeartbeats 500000 in
/-- In the standard model the integer recognition program tests exactly
the finite character rules, with a positive modulus and root order. -/
theorem read_validityBit (raw q h : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hh : 0 < termValue h e) :
    termValue (validityBit raw q h) e = 1 ↔
      Valid (termValue q e) (termValue h e) (digits (termValue raw e) (termValue h e)) := by
  have hs := naturalTerms_sound (validity_verify (Γ := []) raw q h) e (by simp)
  have hholds : termValue (validityBit raw q h) e = 1 ↔
      naturalTerms.Holds (formula (validitySyntax raw q h)) e := ⟨hs.1,hs.2⟩
  refine hholds.trans ?_
  rw [validitySyntax,holds_and,holds_and,holds_and,holds_identity _ _ _ _ hq,
    holds_all,holds_all,holds_ex]
  constructor
  · rintro ⟨hone,hsupp,hmul,⟨i,hi,hni⟩⟩
    refine ⟨hone,fun i hi => (holds_support raw q h e hq i).1 (hsupp i hi),?_,
      ⟨i,hi,(holds_nonprincipal raw h e i).1 hni⟩⟩
    intro i hi j hj
    have productChecks := hmul i hi
    rw [holds_all] at productChecks
    have hCheck := productChecks j (by simpa only [eval_shift] using hj)
    exact (holds_product raw q h e hq hh i j).1 hCheck
  · intro hv
    refine ⟨hv.one,fun i hi => (holds_support raw q h e hq i).2 (hv.support i hi),?_,?_⟩
    · intro i hi
      apply (holds_all (Syn.shift q) (productSyntax raw q h) (Fin.cases i e)).2
      intro j hj
      exact (holds_product raw q h e hq hh i j).2 (hv.mul i hi j (by simpa only [eval_shift] using hj))
    · obtain ⟨i,hi,hni⟩ := hv.nonprincipal
      exact ⟨i,hi,(holds_nonprincipal raw h e i).2 hni⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterVerifier
