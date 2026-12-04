import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageOrbitWords
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageMomentWeight

/-! The entire original large-weight Schur-orbit generating matrix,
in tensor-word and retained monomial order. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageOrbitGenerators

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup subst_table)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthAssignmentHistogram (assignmentCount subst_assignmentCount eval_assignment_count)
open HeckeColengthAverageOrbitIncidence (subst_orbitIncidenceBit)
open HeckeColengthAverageOrbitWords (orbitWordIncidence subst_twoBlockWord)
open HeckeColengthAverageMomentWeight (momentProfile)
open HeckeColengthExponentWords (exponentProfile subst_exponentProfile exponentWords subst_exponentWords exponentCount subst_exponentCount)
open HeckeColengthSelectedDeterminant (residueWordVector)
open StandardArithmetic (eval_monus eval_add eval_succ)
open StandardEuclideanReading (eval_eqb)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalRowMultiplicity (subst_digitRows)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 510000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The weight `rootVector a r` is the number of `r` letters less the
number of `a` letters. Only strict excess above `t` generates the lattice. -/
def largeTensorWeightBit (K d a r t J : PTm k) : PTm k :=
  eqb (monus (succ (t+assignmentCount K d J a)) (assignmentCount K d J r)) zero
ipra_subst largeTensorWeightBit [PTm.subst_monus, PTm.subst_add, ConciseIPRA.PTm.subst_succ,
  ConciseIPRA.PTm.subst_zero, subst_assignmentCount]

/-- The compiled eligibility test reads the exact signed source inequality. -/
theorem large_tensor_weight_reads (K d a r t J : PTm k) (e : Fin k → ℕ) (hK : 0 < termValue K e) :
    let n := termValue d e
    let decode (l : Fin n) := (termValue J e / (termValue K e)^l.val) % termValue K e
    termValue (largeTensorWeightBit K d a r t J) e = 1 ↔
      (termValue t e : ℤ) < ∑ l : Fin n,
        ((if decode l = termValue r e then 1 else 0) - (if decode l = termValue a e then 1 else 0) : ℤ) := by
  intro n decode
  let plus : Fin n → ℕ := fun l => if decode l = termValue r e then 1 else 0
  let minus : Fin n → ℕ := fun l => if decode l = termValue a e then 1 else 0
  rw [largeTensorWeightBit, eval_eqb, eval_monus, eval_succ, eval_add, eval_assignment_count K d J a e hK,
    eval_assignment_count K d J r e hK, show termValue (zero : PTm k) e = 0 from rfl]
  change (if termValue t e + (∑ l : Fin n, minus l) + 1 - (∑ l : Fin n, plus l) = 0 then 1 else 0) = 1 ↔ _
  have weight (l : Fin n) :
      ((if decode l = termValue r e then 1 else 0) - (if decode l = termValue a e then 1 else 0) : ℤ) =
        (plus l : ℤ) - (minus l : ℤ) := by simp [plus, minus, Nat.cast_ite]
  simp only [weight, Finset.sum_sub_distrib, ← Nat.cast_sum]
  let P := ∑ l : Fin n, plus l
  let M := ∑ l : Fin n, minus l
  change (if termValue t e + M + 1 - P = 0 then 1 else 0) = 1 ↔ (termValue t e : ℤ) < (P : ℤ) - M
  have arithmetic : (termValue t e : ℤ) < (P : ℤ) - M ↔ termValue t e + M + 1 ≤ P := by omega
  rw [arithmetic]
  by_cases h : termValue t e + M + 1 ≤ P
  · simp [h, Nat.sub_eq_zero_of_le h]
  · have h' : termValue t e + M + 1 - P ≠ 0 := fun he => h (Nat.sub_eq_zero_iff_le.mp he)
    simp [h, h']

private theorem subst_orbit_word_incidence {m : ℕ} (σ : Fin k → PTm m) (K d r I J M : PTm k) :
    Syn.subst σ (orbitWordIncidence K d r I J M) =
      orbitWordIncidence (Syn.subst σ K) (Syn.subst σ d) (Syn.subst σ r) (Syn.subst σ I) (Syn.subst σ J) (Syn.subst σ M) := by
  simp only [orbitWordIncidence, subst_orbitIncidenceBit, residueWordVector, subst_digitRows, subst_twoBlockWord,
    ConciseIPRA.PTm.subst_succ, PTm.subst_mul]

private def orbitGeneratorEntry (K d a r t I column : PTm k) : PTm k :=
  let P := momentProfile K d
  let m := exponentCount P
  let J := quo column m
  let M := entry (exponentWords P) (rem column m)
  largeTensorWeightBit K d a r t J * orbitWordIncidence K d r I J M
ipra_subst orbitGeneratorEntry [momentProfile, subst_exponentProfile, subst_exponentCount, subst_exponentWords,
  subst_largeTensorWeightBit, subst_orbit_word_incidence, subst_entry, quo, rem, subst_ap2, PTm.subst_mul,
  one, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ]

private def generatorData (K d a r t : PTm k) : PTm k := pairVector 4 ![K,d,a,r,t]
ipra_subst generatorData [pairVector, subst_pairT]

private def generatorBody : PTm 3 :=
  let x := var 2
  orbitGeneratorEntry (pairVectorField 4 x 0) (pairVectorField 4 x 1) (pairVectorField 4 x 2)
    (pairVectorField 4 x 3) (pairVectorField 4 x 4) (var 0) (var 1)

/-- All source tensor words are present. Ineligible words contribute
zero columns, preserving stable original tensor and monomial ordinals. -/
def orbitGeneratorMatrix (K d a r t : PTm k) : PTm k :=
  let rows := pw K d
  table generatorBody rows (rows * exponentCount (momentProfile K d)) (generatorData K d a r t)
ipra_subst orbitGeneratorMatrix [subst_table, subst_generatorData, subst_exponentCount, momentProfile, subst_exponentProfile,
  pw, subst_ap2, PTm.subst_mul, one, ConciseIPRA.PTm.subst_zero, ConciseIPRA.PTm.subst_succ]

/-- Read a live entry of the literal bounded table. -/
theorem orbit_generator_matrix_at (K d a r t I column : PTm k)
    (hi : Γ ⊢[PRAAx] lt I (pw K d))
    (hj : Γ ⊢[PRAAx] lt column (pw K d * exponentCount (momentProfile K d))) :
    let P := momentProfile K d
    let m := exponentCount P
    let J := quo column m
    let M := entry (exponentWords P) (rem column m)
    Γ ⊢[PRAAx] cell (orbitGeneratorMatrix K d a r t) I column ≐
      largeTensorWeightBit K d a r t J * orbitWordIncidence K d r I J M := by
  intro P m J M
  refine (table_lookup generatorBody (pw K d) (pw K d * exponentCount P) (generatorData K d a r t) I column hi hj).eqTrans ?_
  simp only [generatorBody, subst_orbitGeneratorEntry, subst_pairVectorField, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have read (u : Fin 5) : Γ ⊢[PRAAx] pairVectorField 4 (generatorData K d a r t) u ≐ ![K,d,a,r,t] u :=
    pairVectorField_eq 4 ![K,d,a,r,t] (.eqRefl _) u
  change Γ ⊢[PRAAx] _ ≐ orbitGeneratorEntry K d a r t I column
  ipra_congr (orbitGeneratorEntry (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) : PTm 7)
    with [read 0, read 1, read 2, read 3, read 4, .eqRefl I, .eqRefl column]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageOrbitGenerators
