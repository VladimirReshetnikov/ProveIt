import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthQuotientWitness
import IPRADerivations.Foundations.BooleanizationCorollaries

/-!
# Recover the residue unit from the multiplication tensor

Test a bounded residue word against each coordinate vector using
the same vector product as the selected determinant and its quotient.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueUnitSearch

open_ipra exports
open LeanProofs.IPRA.Foundations.BooleanizationCorollaries (first first_le first_found inst2_nf nf)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula bit bit_subst bit_cases bounded_reflection)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_sequence subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (termValue term_subst naturalTerms naturalTerms_sound)
open StandardArithmetic (holds_lt eval_var eval_shift eval_eq_single)
open StandardGaussianFiniteFolds (eval_numeral)
open StandardEuclideanReading (eval_eqb)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthSelectedDeterminant (residueWordVector)
open HeckeColengthQuotientWitness (vectorAgreementBit subst_vectorAgreementBit vector_agreement_at)

set_option autoImplicit false
set_option maxHeartbeats 360000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def coordinateBody : PTm 2 := eqb (var 0) (var 1)

/-- The vector with its one at coordinate `i`. -/
def coordinateVector (D i : PTm k) : PTm k := sequence coordinateBody D i

ipra_subst coordinateVector [subst_sequence]

theorem coordinate_vector_at (D i l : PTm k) (hl : Γ ⊢[PRAAx] lt l D) :
    Γ ⊢[PRAAx] entry (coordinateVector D i) l ≐ eqb l i := by
  simpa [coordinateVector, coordinateBody, inst2] using sequence_decode coordinateBody (x := i) hl

/-- Multiply the candidate unit by the selected elementary vector. -/
def unitProduct (P C W i : PTm k) : PTm k :=
  productVector (modulus P) (productTable P C) (width P)
    (residueWordVector (modulus P) (width P) W) (coordinateVector (width P) i)

ipra_subst unitProduct [subst_productVector, subst_productTable, subst_fstT, subst_sndT, residueWordVector,
  TerminalRowMultiplicity.subst_digitRows, subst_coordinateVector]

/-- Test equality at every output coordinate of the elementary vector. -/
def unitCheck (P C W i : PTm k) : PTm k :=
  vectorAgreementBit (unitProduct P C W i) (coordinateVector (width P) i) (width P)

ipra_subst unitCheck [subst_vectorAgreementBit, subst_unitProduct, subst_coordinateVector, subst_fstT, subst_sndT]

private def unitSyntax (P C W : PTm k) : BFm k :=
  .all (width P) (.eq (unitCheck (Syn.shift P) (Syn.shift C) (Syn.shift W) (var 0)) one)

private theorem subst_unitSyntax {m : ℕ} (σ : Fin k → PTm m) (P C W : PTm k) :
    (unitSyntax P C W).subst σ = unitSyntax (Syn.subst σ P) (Syn.subst σ C) (Syn.subst σ W) := by
  simp only [unitSyntax, BFm.subst, subst_unitCheck, subst_fstT, subst_sndT, Syn.subst_var, Syn.up_zero,
    Foundations.BoundedFormulas.subst_up_shift', LeanProofs.ConciseIPRA.PTm.subst_succ,
    LeanProofs.ConciseIPRA.PTm.subst_zero]

/-- Test multiplication by the candidate against every elementary
vector of the exact input residue basis. -/
def unitBit (P C W : PTm k) : PTm k := bit (unitSyntax (var 0) (var 1) (var 2)) ![P,C,W]

ipra_subst unitBit [bit_subst]

theorem unit_bit_reflect (P C W : PTm k) :
    Γ ⊢[PRAAx] Fm.iff (unitBit P C W ≐ one) (formula (unitSyntax P C W)) := by
  simpa only [unitBit, ← Foundations.BoundedSyntax.formula_subst, subst_unitSyntax, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using
    bounded_reflection (Γ := Γ) (unitSyntax (var 0) (var 1) (var 2)) ![P,C,W]

/-- The full unit test holds precisely when each elementary-vector
test holds, with the index still internal to iPRA. -/
theorem unit_bit_check_at (P C W i : PTm k)
    (h : Γ ⊢[PRAAx] unitBit P C W ≐ one) (hi : Γ ⊢[PRAAx] lt i (width P)) :
    Γ ⊢[PRAAx] unitCheck P C W i ≐ one := by
  have all := (unit_bit_reflect P C W).iffMp h
  have rule : Γ ⊢[PRAAx] lt i (width P) ⟶ unitCheck P C W i ≐ one := by
    ipra_simpa_inst [unitSyntax, formula, Fm.subst_imp, Fm.subst_eq, subst_lt, subst_unitCheck,
      subst_fstT, subst_sndT, LeanProofs.ConciseIPRA.PTm.subst_succ,
      LeanProofs.ConciseIPRA.PTm.subst_zero] using Prf.allE i all
  exact rule.impE hi

theorem unit_bit_coordinate_at (P C W i l : PTm k)
    (h : Γ ⊢[PRAAx] unitBit P C W ≐ one)
    (hi : Γ ⊢[PRAAx] lt i (width P)) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (unitProduct P C W i) l ≐ eqb l i :=
  (vector_agreement_at _ _ _ _ (unit_bit_check_at P C W i h hi) hl).eqTrans
    (coordinate_vector_at (width P) i l hl)

private def candidateBody : PTm 2 := unitBit (fstT (var 1)) (sndT (var 1)) (var 0)

private theorem candidate_body_at (P C W : PTm k) :
    Γ ⊢[PRAAx] inst2 candidateBody W (pairT P C) ≐ unitBit P C W := by
  simp only [candidateBody, inst2, subst_unitBit, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (unitBit (var 0) (var 1) (var 2) : PTm 3) with
    [fst_pair P C, snd_pair P C, .eqRefl W]

/-- The first unit word in the literal base-`q` search interval.
Failure has the value `q^d`. -/
def residueUnitWord (P C : PTm k) : PTm k :=
  first candidateBody (pw (modulus P) (width P)) (pairT P C)

ipra_subst residueUnitWord [first, Search.mu, subst_ap2, subst_pairT, subst_fstT, subst_sndT]

theorem residue_unit_word_le (P C : PTm k) :
    Γ ⊢[PRAAx] le (residueUnitWord P C) (pw (modulus P) (width P)) :=
  first_le candidateBody _ _

theorem residue_unit_word_accepted (P C : PTm k)
    (h : Γ ⊢[PRAAx] lt (residueUnitWord P C) (pw (modulus P) (width P))) :
    Γ ⊢[PRAAx] unitBit P C (residueUnitWord P C) ≐ one := by
  let W := residueUnitWord P C
  have eq := candidate_body_at (Γ := Γ) P C W
  have cases : Γ ⊢[PRAAx] (unitBit P C W ≐ zero) ⋎ (unitBit P C W ≐ one) := by
    unfold unitBit
    exact bit_cases _ _
  have casesBody : Γ ⊢[PRAAx]
      (inst2 candidateBody W (pairT P C) ≐ zero) ⋎ (inst2 candidateBody W (pairT P C) ≐ one) :=
    .orE cases (.orI₁ (eq.wk.eqTrans Prf.hyp0)) (.orI₂ (eq.wk.eqTrans Prf.hyp0))
  exact eq.eqSymm.eqTrans (first_found candidateBody casesBody h)

theorem residue_unit_word_of_witness (P C W : PTm k)
    (hw : Γ ⊢[PRAAx] lt W (pw (modulus P) (width P))) (h : Γ ⊢[PRAAx] unitBit P C W ≐ one) :
    Γ ⊢[PRAAx] lt (residueUnitWord P C) (pw (modulus P) (width P)) := by
  have chosen := (candidate_body_at P C W).eqTrans h
  have zeroProof : Γ ⊢[PRAAx] inst2 (nf candidateBody) W (pairT P C) ≐ zero := by
    rw [inst2_nf]
    exact (congrMonus (.eqRefl one) chosen).eqTrans (monus_self one)
  exact (Search.search_found zeroProof hw).andE₁

private theorem eval_check_at (P C W : PTm k) (e : Fin k → ℕ) (i : ℕ) :
    termValue (unitCheck P C W (num i)) e =
      termValue (unitCheck (Syn.shift P) (Syn.shift C) (Syn.shift W) (var 0)) (Fin.cases i e) := by
  have h := term_subst (unitCheck (Syn.shift P) (Syn.shift C) (Syn.shift W) (var 0))
    (Syn.inst (num i)) e
  have val : (fun j => termValue (Syn.inst (num i : PTm k) j) e) = Fin.cases i e := by
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j
    · simp only [Syn.inst_zero, Fin.cases_zero, eval_numeral]
    · rfl
  simpa only [val, subst_unitCheck, Syn.subst_inst_shift, Syn.subst_var, Syn.inst_zero] using h

/-- The executable unit checker reads as the finite family of
elementary-vector tests. -/
theorem read_unit_bit (P C W : PTm k) (e : Fin k → ℕ) :
    termValue (unitBit P C W) e = 1 ↔
      ∀ i : Fin (termValue (width P) e), termValue (unitCheck P C W (num i.val)) e = 1 := by
  have h := naturalTerms_sound (unit_bit_reflect (Γ := []) P C W) e (by simp)
  have reflection : termValue (unitBit P C W) e = termValue one e ↔
      naturalTerms.Holds (formula (unitSyntax P C W)) e := ⟨h.1, h.2⟩
  rw [show termValue (one : PTm k) e = 1 from eval_numeral 1 e] at reflection
  refine reflection.trans ?_
  change (∀ i : ℕ, naturalTerms.Holds (lt (var 0) (Syn.shift (width P))) (Fin.cases i e) →
    termValue (unitCheck (Syn.shift P) (Syn.shift C) (Syn.shift W) (var 0)) (Fin.cases i e) =
      termValue one (Fin.cases i e)) ↔ _
  simp only [holds_lt, eval_var, eval_shift, Fin.cases_zero, ← eval_check_at]
  exact ⟨fun f i => f i.val i.isLt, fun f i hi => f ⟨i, hi⟩⟩

/-- Read the elementary vector at a live coordinate in the standard
model. -/
theorem read_coordinate_vector (D : PTm k) (e : Fin k → ℕ) (i l : Fin (termValue D e)) :
    termValue (entry (coordinateVector D (num i.val)) (num l.val)) e = if l = i then 1 else 0 := by
  have hl := (holds_lt (num l.val) D e).2 (by simpa only [eval_numeral] using l.isLt)
  rw [eval_eq_single e hl (coordinate_vector_at D (num i.val) (num l.val) Prf.hyp0),
    eval_eqb, eval_numeral, eval_numeral]
  simp only [Fin.ext_iff]

/-- At the standard values the actual bounded search succeeds and
returns a passing word as soon as a supplied in-range word passes. -/
theorem read_residue_unit_word_of_witness (P C W : PTm k) (e : Fin k → ℕ)
    (hw : termValue W e < termValue (pw (modulus P) (width P)) e)
    (h : termValue (unitBit P C W) e = 1) :
    termValue (residueUnitWord P C) e < termValue (pw (modulus P) (width P)) e ∧
      termValue (unitBit P C (residueUnitWord P C)) e = 1 := by
  let bound := pw (modulus P) (width P)
  let result := residueUnitWord P C
  let Δ := [unitBit P C W ≐ one, lt W bound]
  have valid : ∀ f ∈ Δ, naturalTerms.Holds f e := by
    have accepted : naturalTerms.Holds (unitBit P C W ≐ one) e := h.trans (eval_numeral 1 e).symm
    have bounded := (holds_lt W bound e).2 hw
    simp [Δ, accepted, bounded]
  have existsProof := residue_unit_word_of_witness (Γ := Δ) P C W Prf.hyp0.wk Prf.hyp0
  have acceptProof := residue_unit_word_accepted P C existsProof
  exact ⟨(holds_lt result bound e).1 (naturalTerms_sound existsProof e valid),
    (naturalTerms_sound acceptProof e valid).trans (eval_numeral 1 e)⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueUnitSearch
