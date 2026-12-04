import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalFiniteAlgebraEmbedding
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingCyclicValues

/-!
# A common literal algebra for the root-of-unity sample columns

The cyclic multiplication tensor reduces the sum of the two basis
exponents modulo the sample order. Every complex image of the cyclic
generator satisfying the defining relation reads the same arithmetic code.
Materialize the already verified coefficient rows as vectors in this algebra.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFiniteCyclicAlgebra

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms termValue)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero subst_qzero)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qone subst_qone)
open LeanProofs.IPRA.Analysis.RationalArithmetic (select subst_select select_zero select_one)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open ComplexPhaseReading (read_qone)
open StandardArithmetic (eval_add eval_eq_single eval_rem eval_succ holds_lt)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (eval_numeral read_eq_of_value_eq read_qzero)
open TerminalFillingCyclicValues (cyclicCoefficient subst_cyclicCoefficient read_filling_cyclic_unit_sample)
open TerminalFillingCyclotomicReading (coefficientUnitSample)
open TerminalFillingPolynomialRows (commonHorizon coefficientTable)
open TerminalFiniteAlgebraEmbedding (basisProductEntry readBasisVector basisProductVector basis_product_reads_mul)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def cyclicSlot (H i j l : PTm k) : PTm k :=
  select (eqb (rem (i+j) (succ H)) l) qzero qone

ipra_subst cyclicSlot [subst_select, subst_eqb, rem, subst_ap2, PTm.subst_add, PTm.subst_succ,
  subst_qzero, subst_qone]

private def slotData (H i j : PTm k) : PTm k := pairT H (pairT i j)

ipra_subst slotData [subst_pairT]

private def slotBody : PTm 2 :=
  cyclicSlot (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

private def cyclicConstants (H i j : PTm k) : PTm k := sequence slotBody (succ H) (slotData H i j)

ipra_subst cyclicConstants [subst_sequence, PTm.subst_succ, subst_slotData]

private theorem cyclic_constants_at (H i j l : PTm k) (h : Γ ⊢[PRAAx] lt l (succ H)) :
    Γ ⊢[PRAAx] entry (cyclicConstants H i j) l ≐ cyclicSlot H i j l := by
  refine (sequence_decode slotBody h).eqTrans ?_
  simp only [slotBody, slotData, inst2, subst_cyclicSlot, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) H (pairT i j)
  ipra_congr (cyclicSlot (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair H (pairT i j), (congrFst tail).eqTrans (fst_pair i j),
      (congrSnd tail).eqTrans (snd_pair i j), .eqRefl l]

private def tableBody : PTm 3 := cyclicConstants (var 2) (var 0) (var 1)

/-- The multiplication tensor of the finite algebra defined by `X^(H+1) = 1`. -/
def cyclicPowerTable (H : PTm k) : PTm k := table tableBody (succ H) (succ H) H

/-- Each actual table slot is the cyclic delta for the sum of the input exponents. -/
theorem cyclic_power_table_at (H i j l : PTm k) (hi : Γ ⊢[PRAAx] lt i (succ H))
    (hj : Γ ⊢[PRAAx] lt j (succ H)) (hl : Γ ⊢[PRAAx] lt l (succ H)) :
    Γ ⊢[PRAAx] basisProductEntry (cyclicPowerTable H) i j l ≐ cyclicSlot H i j l := by
  have h : Γ ⊢[PRAAx] cell (cyclicPowerTable H) i j ≐ cyclicConstants H i j := by
    simpa only [cyclicPowerTable, tableBody, inst3, subst_cyclicConstants, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using table_lookup tableBody (succ H) (succ H) H i j hi hj
  exact (entry_congr h (.eqRefl l)).eqTrans (cyclic_constants_at H i j l hl)

private theorem read_cyclic_slot (H i j l : PTm k) (e : Fin k → ℕ) :
    readGaussian (cyclicSlot H i j l) e =
      if (termValue i e + termValue j e) % (termValue H e + 1) = termValue l e then 1 else 0 := by
  let bit := eqb (rem (i+j) (succ H)) l
  have pos : 0 < termValue (succ H) e := by rw [eval_succ]; exact Nat.succ_pos _
  have bitValue : termValue bit e =
      if (termValue i e + termValue j e) % (termValue H e + 1) = termValue l e then 1 else 0 := by
    rw [StandardEuclideanReading.eval_eqb, eval_rem _ _ _ pos, eval_add, eval_succ]
  split
  · have on : naturalTerms.Holds (bit ≐ one) e := by
      change termValue bit e = termValue one e
      rw [bitValue, if_pos ‹_›]
      rfl
    exact (read_eq_of_value_eq e (eval_eq_single e on (select_one _ _ _ Prf.hyp0))).trans (read_qone e)
  · have off : naturalTerms.Holds (bit ≐ zero) e := by
      change termValue bit e = termValue zero e
      rw [bitValue, if_neg ‹_›]
      rfl
    exact (read_eq_of_value_eq e (eval_eq_single e off (select_zero _ _ _ Prf.hyp0))).trans (read_qzero e)

private theorem read_cyclic_power_table_at (H : PTm k) (e : Fin k → ℕ)
    (i j l : Fin (termValue (succ H) e)) :
    readGaussian (basisProductEntry (cyclicPowerTable H) (num i.val) (num j.val) (num l.val)) e =
      if (i.val + j.val) % (termValue H e + 1) = l.val then 1 else 0 := by
  have b (a : Fin (termValue (succ H) e)) : naturalTerms.Holds (lt (num a.val) (succ H)) e :=
    (holds_lt _ _ e).mpr (by simpa only [eval_numeral] using a.isLt)
  have guard : naturalTerms.Holds (lt (num i.val) (succ H) ⋏ lt (num j.val) (succ H) ⋏
      lt (num l.val) (succ H)) e := ⟨b i, b j, b l⟩
  rw [read_eq_of_value_eq e (eval_eq_single e guard
    (cyclic_power_table_at H (num i.val) (num j.val) (num l.val)
      Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂))]
  simp only [read_cyclic_slot, eval_numeral]

/-- The exact finite multiplication table works for all images of the cyclic
generator satisfying its defining equation. -/
theorem cyclic_power_embedding_law (H : PTm k) (e : Fin k → ℕ) (ζ : ℂ)
    (hζ : ζ ^ (termValue H e + 1) = 1) (i j : Fin (termValue (succ H) e)) :
    ζ ^ i.val * ζ ^ j.val = ∑ l : Fin (termValue (succ H) e),
      readGaussian (basisProductEntry (cyclicPowerTable H) (num i.val) (num j.val) (num l.val)) e * ζ ^ l.val := by
  classical
  simp only [read_cyclic_power_table_at]
  rw [← pow_add, pow_eq_pow_mod (i.val + j.val) hζ]
  let l : Fin (termValue (succ H) e) := ⟨(i.val+j.val) % (termValue H e + 1), by
    exact (Nat.mod_lt (i.val+j.val) (Nat.succ_pos (termValue H e))).trans_le
      (Nat.le_of_eq (eval_succ H e).symm)⟩
  rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
  · simp [l]
  · intro a _ ha
    have miss : (i.val+j.val) % (termValue H e + 1) ≠ a.val := fun h => ha (Fin.ext h.symm)
    simp [miss]

private def sampleData (C H j : PTm k) : PTm k := pairT C (pairT H j)

ipra_subst sampleData [subst_pairT]

private def sampleBody : PTm 2 :=
  cyclicCoefficient (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)

/-- Materialize the coefficients of the actual cyclic sample in the common basis. -/
def cyclicSampleVector (C H j : PTm k) : PTm k := sequence sampleBody (succ H) (sampleData C H j)

theorem cyclic_sample_vector_length (C H j : PTm k) :
    Γ ⊢[PRAAx] length (cyclicSampleVector C H j) ≐ succ H := sequence_length _ _ _

/-- Read a live basis coefficient of the computed sample. -/
theorem cyclic_sample_vector_at (C H j l : PTm k) (hl : Γ ⊢[PRAAx] lt l (succ H)) :
    Γ ⊢[PRAAx] entry (cyclicSampleVector C H j) l ≐ cyclicCoefficient C H j l := by
  refine (sequence_decode sampleBody hl).eqTrans ?_
  simp only [sampleBody, sampleData, inst2, subst_cyclicCoefficient, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) C (pairT H j)
  ipra_congr (cyclicCoefficient (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair C (pairT H j), (congrFst tail).eqTrans (fst_pair H j),
      (congrSnd tail).eqTrans (snd_pair H j), .eqRefl l]

private theorem read_cyclic_sample_vector (C H j : PTm k) (e : Fin k → ℕ)
    (l : Fin (termValue (succ H) e)) :
    readGaussian (entry (cyclicSampleVector C H j) (num l.val)) e = readGaussian (cyclicCoefficient C H j (num l.val)) e := by
  have hl : naturalTerms.Holds (lt (num l.val) (succ H)) e :=
    (holds_lt _ _ e).mpr (by simpa only [eval_numeral] using l.isLt)
  exact read_eq_of_value_eq e (eval_eq_single e hl (cyclic_sample_vector_at C H j (num l.val) Prf.hyp0))

/-- The algebra vector of an actual marked coefficient row reads the same unit
sample as the previous complex construction. It can now be passed to the
common coded algebra operations. -/
theorem read_filling_cyclic_algebra_sample (F B b d r s : PTm k) (e : Fin k → ℕ)
    (i : Fin (termValue s e)) (j : Fin (termValue (commonHorizon F B b d r s) e + 1)) :
    let H := commonHorizon F B b d r s
    let C := entry (coefficientTable B b d s H) (num i.val)
    let ζ := Complex.exp (2 * Real.pi * Complex.I / (termValue H e + 1 : ℕ))
    readBasisVector (RingHom.id ℂ) (cyclicSampleVector C H (num j.val)) (succ H) e (fun l => ζ ^ l.val) =
      coefficientUnitSample F B b d r s e i j := by
  intro H C ζ
  unfold readBasisVector
  simp only [RingHom.id_apply, read_cyclic_sample_vector]
  calc
    _ = ∑ l ∈ Finset.range (termValue (succ H) e),
        readGaussian (cyclicCoefficient C H (num j.val) (num l)) e * ζ ^ l :=
      Fin.sum_univ_eq_sum_range (fun l : ℕ =>
        readGaussian (cyclicCoefficient C H (num j.val) (num l)) e * ζ ^ l) _
    _ = _ := by
      rw [eval_succ]
      exact read_filling_cyclic_unit_sample F B b d r s e i j

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFiniteCyclicAlgebra
