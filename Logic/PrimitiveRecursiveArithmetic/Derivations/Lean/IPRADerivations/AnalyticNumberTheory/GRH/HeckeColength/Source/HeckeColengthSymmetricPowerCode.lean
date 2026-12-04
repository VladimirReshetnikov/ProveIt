import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAssignmentHistogram
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthSelectedDeterminant

/-!
# Compile the ordered assignments for one symmetric-power entry

Each candidate is a length-`N` base-`d` row word. Multiply the
literal raw matrix entries from that word and the supplied ordered
column factors, then retain the product at the requested histogram.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSymmetricPowerCode

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.BoundedSyntax (bit_cases)
open HeckeColengthPackedMinor (modulus width unitWord read_digit)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (subst_digitRows)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open HeckeColengthResidueAlgebra
  (productFold subst_productFold product_fold_reads_prod readResidueVector read_residue_vector_of_value_eq)
open HeckeColengthResidueSums (weightedVector weightedCoordinate subst_weightedVector weighted_vector_at
  weighted_vector_reads_sum)
open HeckeColengthAssignmentHistogram
  (assignmentCount assignmentBit subst_assignmentBit eval_assignment_bit_iff eval_assignment_count)
open StandardArithmetic (eval_pw eval_zero)
open StandardGaussianFiniteFolds (eval_numeral)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 380000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def factorData (M d J W : PTm k) : PTm k := pairT (pairT M d) (pairT J W)

ipra_subst factorData [subst_pairT]

private def rawFactor (M d J W i : PTm k) : PTm k :=
  cell M (digit d W i) (digit d J i)

ipra_subst rawFactor [subst_cell, subst_digit]

private def factorBody : PTm 2 :=
  rawFactor (fstT (fstT (var 1))) (sndT (fstT (var 1)))
    (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

private theorem factor_body_at (M d J W i : PTm k) :
    Γ ⊢[PRAAx] inst2 factorBody i (factorData M d J W) ≐ rawFactor M d J W i := by
  simp only [factorBody, factorData, inst2, subst_rawFactor, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have md := fst_pair (Γ := Γ) (pairT M d) (pairT J W)
  have jw := snd_pair (Γ := Γ) (pairT M d) (pairT J W)
  ipra_congr (rawFactor (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [(congrFst md).eqTrans (fst_pair M d), (congrSnd md).eqTrans (snd_pair M d),
      (congrFst jw).eqTrans (fst_pair J W), (congrSnd jw).eqTrans (snd_pair J W), .eqRefl i]

private def productTerm (P C M d N J W : PTm k) : PTm k :=
  productFold factorBody (modulus P) (productTable P C) (width P)
    (residueWordVector (modulus P) (width P) (unitWord P)) N (factorData M d J W)

ipra_subst productTerm [subst_productFold, subst_productTable, residueWordVector, subst_digitRows,
  subst_factorData, subst_fstT, subst_sndT]

private def assignmentData (P C M d N J A : PTm k) : PTm k :=
  pairT (pairT P C) (pairT (pairT M d) (pairT N (pairT J A)))

ipra_subst assignmentData [subst_pairT]

private def productBody : PTm 2 :=
  productTerm (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (fstT (sndT (var 1))))
    (sndT (fstT (sndT (var 1)))) (fstT (sndT (sndT (var 1))))
    (fstT (sndT (sndT (sndT (var 1))))) (var 0)

private def keepBody : PTm 2 :=
  assignmentBit (sndT (fstT (sndT (var 1)))) (fstT (sndT (sndT (var 1)))) (var 0)
    (sndT (sndT (sndT (sndT (var 1)))))

private theorem product_body_at (P C M d N J A W : PTm k) :
    Γ ⊢[PRAAx] inst2 productBody W (assignmentData P C M d N J A) ≐ productTerm P C M d N J W := by
  simp only [productBody, assignmentData, inst2, subst_productTerm, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have pc := fst_pair (Γ := Γ) (pairT P C) (pairT (pairT M d) (pairT N (pairT J A)))
  have tail := snd_pair (Γ := Γ) (pairT P C) (pairT (pairT M d) (pairT N (pairT J A)))
  have md := (congrFst tail).eqTrans (fst_pair (pairT M d) (pairT N (pairT J A)))
  have nja := (congrSnd tail).eqTrans (snd_pair (pairT M d) (pairT N (pairT J A)))
  have ja := (congrSnd nja).eqTrans (snd_pair N (pairT J A))
  ipra_congr (productTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [(congrFst pc).eqTrans (fst_pair P C), (congrSnd pc).eqTrans (snd_pair P C),
      (congrFst md).eqTrans (fst_pair M d), (congrSnd md).eqTrans (snd_pair M d),
      (congrFst nja).eqTrans (fst_pair N (pairT J A)), (congrFst ja).eqTrans (fst_pair J A), .eqRefl W]

private theorem keep_body_at (P C M d N J A W : PTm k) :
    Γ ⊢[PRAAx] inst2 keepBody W (assignmentData P C M d N J A) ≐ assignmentBit d N W A := by
  simp only [keepBody, assignmentData, inst2, subst_assignmentBit, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) (pairT P C) (pairT (pairT M d) (pairT N (pairT J A)))
  have md := (congrFst tail).eqTrans (fst_pair (pairT M d) (pairT N (pairT J A)))
  have nja := (congrSnd tail).eqTrans (snd_pair (pairT M d) (pairT N (pairT J A)))
  have ja := (congrSnd nja).eqTrans (snd_pair N (pairT J A))
  ipra_congr (assignmentBit (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [(congrSnd md).eqTrans (snd_pair M d), (congrFst nja).eqTrans (fst_pair N (pairT J A)),
      .eqRefl W, (congrSnd ja).eqTrans (snd_pair J A)]

/-- Compile one original symmetric-power cell from its raw base
matrix, ordered column factors and target exponent counts. -/
def symmetricPowerCell (P C M d N J A : PTm k) : PTm k :=
  weightedVector keepBody productBody (modulus P) (width P) (pw d N) (assignmentData P C M d N J A)

ipra_subst symmetricPowerCell [subst_weightedVector, subst_assignmentData, subst_fstT, subst_sndT]

theorem symmetric_power_cell_at (P C M d N J A l : PTm k) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (symmetricPowerCell P C M d N J A) l ≐ weightedCoordinate keepBody productBody
      (modulus P) (pw d N) (assignmentData P C M d N J A) l :=
  weighted_vector_at _ _ _ _ _ _ _ hl

private theorem eval_assignment_guard (d N W A : PTm k) (e : Fin k → ℕ) :
    termValue (assignmentBit d N W A) e =
      if ∀ r : Fin (termValue d e),
        termValue (assignmentCount d N W (num r.val)) e = termValue (entry A (num r.val)) e
      then 1 else 0 := by
  have bitProof : ([] : List (Fm PTm k)) ⊢[PRAAx]
      (assignmentBit d N W A ≐ zero) ⋎ (assignmentBit d N W A ≐ one) := by
    unfold assignmentBit
    exact bit_cases _ _
  have h := naturalTerms_sound bitProof e (by simp)
  change termValue (assignmentBit d N W A) e = termValue zero e ∨
    termValue (assignmentBit d N W A) e = termValue one e at h
  rw [eval_zero, show termValue (one : PTm k) e = 1 from eval_numeral 1 e] at h
  rcases h with h0 | h1
  · rw [h0, if_neg]
    intro valid
    have h1 := (eval_assignment_bit_iff d N W A e).2 valid
    omega
  · rw [h1, if_pos ((eval_assignment_bit_iff d N W A e).1 h1)]

/-- Each coefficient is the sum of the literal retained products,
with its ordered factors and row counts visible. -/
theorem symmetric_power_cell_reads_word_sum {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C M d N J A : PTm k)
    (hq : 0 < termValue (modulus P) e) (basis : Fin (termValue (width P) e) → K)
    (hTable : ∀ a b, basis a * basis b = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num a.val) (num b.val) (num l.val)) e) * basis l)
    (hUnit : readResidueVector φ (residueWordVector (modulus P) (width P) (unitWord P)) (width P) basis = 1) :
    readResidueVector φ (symmetricPowerCell P C M d N J A) (width P) basis =
      ∑ w ∈ Finset.range ((termValue d e) ^ (termValue N e)),
        if (∀ r : Fin (termValue d e),
          termValue (assignmentCount d N (num w) (num r.val)) e = termValue (entry A (num r.val)) e) then
          ∏ i ∈ Finset.range (termValue N e),
            readResidueVector φ (cell M (digit d (num w) (num i)) (digit d J (num i))) (width P) basis
        else 0 := by
  unfold symmetricPowerCell
  rw [weighted_vector_reads_sum φ _ _ _ _ _ hq, eval_pw]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [StandardArithmetic.eval_eq e (keep_body_at P C M d N J A (num w)), eval_assignment_guard]
  split_ifs with h
  · simp only [Nat.cast_one, map_one, _root_.one_mul]
    rw [read_residue_vector_of_value_eq φ (width P) basis
      (StandardArithmetic.eval_eq e (product_body_at P C M d N J A (num w))), productTerm,
      product_fold_reads_prod φ _ _ _ _ _ _ hq basis hTable hUnit]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact read_residue_vector_of_value_eq φ (width P) basis
      (StandardArithmetic.eval_eq e (factor_body_at M d J (num w) (num i)))
  · simp

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSymmetricPowerCode
