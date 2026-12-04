import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthSymmetricPowerCode
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthSymmetricAssignment

/-!
# Read the computed symmetric-power cell as the source coefficient

Every base-rank assignment word represents exactly one ordered
assignment. Its actual histogram and raw matrix products read the
same coefficient of the literal linear factors.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSymmetricPowerReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthPackedMinor (modulus width unitWord read_digit)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open HeckeColengthResidueAlgebra (readResidueVector read_residue_vector_of_value_eq)
open HeckeColengthAssignmentHistogram (assignmentCount eval_assignment_count)
open HeckeColengthSymmetricAssignment (rowHistogram coefficient_eq_assignment_sum)
open HeckeColengthSymmetricPowerCode (symmetricPowerCell symmetric_power_cell_reads_word_sum)
open RuntimeDeterminantPermutationReading (digits_of_list eval_entry)
open StandardGaussianFiniteFolds (eval_numeral)
open MvPolynomial

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 410000

variable {k : ℕ}

/-- Decode all ordered row choices in the original factor order. -/
def assignmentRows {d N : ℕ} (hd : 0 < d) (w : Fin (d^N)) (i : Fin N) : Fin d :=
  ⟨(w.val / d^i.val) % d, Nat.mod_lt _ hd⟩

private theorem assignment_rows_surjective {d N : ℕ} (hd : 1 < d) :
    Function.Surjective (assignmentRows (N := N) (Nat.zero_lt_of_lt hd)) := by
  intro f
  let xs := List.ofFn (fun i : Fin N => (f i).val)
  have hf : ∀ a ∈ xs, a < d := by
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact (f i).isLt
  let w : Fin (d^N) := ⟨Nat.ofDigits d xs,
    by simpa only [xs, List.length_ofFn] using Nat.ofDigits_lt_base_pow_length hd hf⟩
  refine ⟨w, ?_⟩
  funext i
  apply Fin.ext
  change (Nat.ofDigits d xs / d^i.val) % d = (f i).val
  have h := digits_of_list d hd xs i.val (by simpa only [xs, List.length_ofFn] using i.isLt) hf
  simpa only [xs, List.getElem_ofFn] using h

/-- The actual full assignment range is in bijection with the ordered
choices of output rows. -/
noncomputable def assignmentEquiv {d N : ℕ} (hd : 1 < d) : Fin (d^N) ≃ (Fin N → Fin d) :=
  Equiv.ofBijective (assignmentRows (Nat.zero_lt_of_lt hd))
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨assignment_rows_surjective hd, by simp⟩)

/-- Given the exact raw letter entries and the input and output
exponents, the computed cell reads the coefficient of the literal
ordered linear factors. -/
theorem symmetric_power_cell_reads_coefficient {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C M d N J A : PTm k)
    (hq : 0 < termValue (modulus P) e) (hd : 1 < termValue d e) (basis : Fin (termValue (width P) e) → K)
    (hTable : ∀ a b, basis a * basis b = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num a.val) (num b.val) (num l.val)) e) * basis l)
    (hUnit : readResidueVector φ (residueWordVector (modulus P) (width P) (unitWord P)) (width P) basis = 1)
    (matrix : Fin (termValue d e) → Fin (termValue d e) → K)
    (columns : Fin (termValue N e) → Fin (termValue d e)) (α : Fin (termValue d e) →₀ ℕ)
    (hMatrix : ∀ r c, readResidueVector φ (cell M (num r.val) (num c.val)) (width P) basis = matrix r c)
    (hColumns : ∀ i, termValue (digit d J (num i.val)) e = (columns i).val)
    (hAlpha : ∀ r : Fin (termValue d e), termValue (entry A (num r.val)) e = α r) :
    readResidueVector φ (symmetricPowerCell P C M d N J A) (width P) basis =
      coeff α (∏ i : Fin (termValue N e), ∑ r : Fin (termValue d e), MvPolynomial.C (matrix r (columns i)) * MvPolynomial.X r) := by
  classical
  rw [symmetric_power_cell_reads_word_sum φ _ _ _ _ _ _ hq basis hTable hUnit,
    ← Fin.sum_univ_eq_sum_range, coefficient_eq_assignment_sum]
  let enum := assignmentEquiv (N := termValue N e) hd
  refine (Finset.sum_congr rfl fun w _ => ?_).trans (enum.sum_comp _)
  have hCount (r : Fin (termValue d e)) :
      termValue (assignmentCount d N (num w.val) (num r.val)) e = rowHistogram (enum w) r := by
    rw [eval_assignment_count _ _ _ _ e (Nat.zero_lt_of_lt hd), eval_numeral, eval_numeral]
    unfold rowHistogram
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if (enum w i).val = r.val then 1 else 0) = if enum w i = r then 1 else 0
    simp only [Fin.val_inj]
  simp_rw [hCount, hAlpha]
  split_ifs
  · rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hRow : termValue (digit d (num w.val) (num i.val)) e = (enum w i).val := by
      rw [read_digit _ _ _ e (Nat.zero_lt_of_lt hd), eval_numeral, eval_numeral]
      rfl
    have hCell : termValue (cell M (digit d (num w.val) (num i.val)) (digit d J (num i.val))) e =
        termValue (cell M (num (enum w i).val) (num (columns i).val)) e := by
      simp only [cell, eval_entry, eval_numeral, hRow, hColumns]
    rw [read_residue_vector_of_value_eq φ (width P) basis hCell, hMatrix]
  · rfl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSymmetricPowerReading
