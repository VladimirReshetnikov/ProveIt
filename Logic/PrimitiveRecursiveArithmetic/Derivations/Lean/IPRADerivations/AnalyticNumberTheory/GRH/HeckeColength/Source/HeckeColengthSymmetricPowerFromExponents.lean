import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthColumnReading

/-!
# Compute the symmetric power from both exponent buffers

The ordered column factors are selected by the compiled histogram
search. Their product is exactly the original input monomial after
linear substitution.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSymmetricPowerFromExponents

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open HeckeColengthResidueAlgebra (readResidueVector)
open HeckeColengthColumnWord (columnWord subst_columnWord)
open HeckeColengthColumnReading (readColumns read_columns_digit read_columns_histogram)
open HeckeColengthSymmetricAssignment (rowHistogram)
open HeckeColengthSymmetricPowerCode (symmetricPowerCell subst_symmetricPowerCell)
open HeckeColengthSymmetricPowerReading (symmetric_power_cell_reads_coefficient)
open MvPolynomial (coeff)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 410000

variable {k : ℕ}

/-- Compute the original symmetric-power entry using only the raw
letter matrix and the target and input exponent buffers. -/
def symmetricPowerFromExponents (P C M d N A B : PTm k) : PTm k :=
  symmetricPowerCell P C M d N (columnWord d N B) A

ipra_subst symmetricPowerFromExponents [subst_symmetricPowerCell, subst_columnWord]

/-- The literal object reads as the source coefficient after linear
substitution of the input powers, without an external column word. -/
theorem symmetric_power_from_exponents_reads_coeff {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C M d N A B : PTm k)
    (hq : 0 < termValue (modulus P) e) (hd : 1 < termValue d e) (basis : Fin (termValue (width P) e) → K)
    (hTable : ∀ a b, basis a * basis b = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num a.val) (num b.val) (num l.val)) e) * basis l)
    (hUnit : readResidueVector φ (residueWordVector (modulus P) (width P) (unitWord P)) (width P) basis = 1)
    (matrix : Fin (termValue d e) → Fin (termValue d e) → K)
    (α β : Fin (termValue d e) →₀ ℕ)
    (hMatrix : ∀ r c, readResidueVector φ (cell M (num r.val) (num c.val)) (width P) basis = matrix r c)
    (hAlpha : ∀ r : Fin (termValue d e), termValue (entry A (num r.val)) e = α r)
    (hBeta : ∀ c : Fin (termValue d e), termValue (entry B (num c.val)) e = β c)
    (hDegree : (∑ c : Fin (termValue d e), β c) = termValue N e) :
    readResidueVector φ (symmetricPowerFromExponents P C M d N A B) (width P) basis =
      coeff α (∏ c : Fin (termValue d e),
        (∑ r : Fin (termValue d e), MvPolynomial.C (matrix r c) * MvPolynomial.X r)^β c) := by
  classical
  let columns := readColumns d N B e (Nat.zero_lt_of_lt hd)
  let linear (c : Fin (termValue d e)) : MvPolynomial (Fin (termValue d e)) K :=
    ∑ r : Fin (termValue d e), MvPolynomial.C (matrix r c) * MvPolynomial.X r
  have degree : (∑ c : Fin (termValue d e), termValue (entry B (num c.val)) e) = termValue N e := by
    simpa only [hBeta] using hDegree
  have histogram (c : Fin (termValue d e)) : rowHistogram columns c = β c :=
    (read_columns_histogram d N B e hd degree c).trans (hBeta c)
  have grouped : (∏ i : Fin (termValue N e), linear (columns i)) =
      ∏ c : Fin (termValue d e), linear c ^ β c := by
    calc
      _ = ∏ c : Fin (termValue d e), ∏ i ∈ (Finset.univ.filter fun i => columns i = c), linear c :=
        (Finset.prod_fiberwise' (Finset.univ : Finset (Fin (termValue N e))) columns linear).symm
      _ = _ := by
        refine Finset.prod_congr rfl fun c _ => ?_
        have card : (Finset.univ.filter fun i => columns i = c).card = β c := by
          rw [← histogram c, rowHistogram, ← Finset.sum_filter]
          simp
        rw [Finset.prod_const, card]
  unfold symmetricPowerFromExponents
  exact (symmetric_power_cell_reads_coefficient φ _ _ _ _ _ _ hq hd basis hTable hUnit matrix columns α
    hMatrix (read_columns_digit d N B e (Nat.zero_lt_of_lt hd)) hAlpha).trans (congrArg (coeff α) grouped)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSymmetricPowerFromExponents
