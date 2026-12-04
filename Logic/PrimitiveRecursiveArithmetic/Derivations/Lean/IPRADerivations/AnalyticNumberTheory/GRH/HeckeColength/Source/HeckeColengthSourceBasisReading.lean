import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthSourceBasisEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthLocalizedQuotientReading

/-!
# Read the finite source coefficient evaluator in the local ring
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSourceBasisReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open HeckeColengthPackedMinor (modulus width read_digit)
open HeckeColengthResidueAlgebra (readResidueVector)
open HeckeColengthSelectedDeterminant (residueWordVector read_residue_word_vector_at)
open HeckeColengthSourceBasisEvaluation (sourceBasisWord subst_sourceBasisWord read_source_basis_word_digit)
open HeckeColengthPackedProducts (productTable)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open HeckeColengthLocalizedQuotient (localizedQuotientWord subst_localizedQuotientWord wordVector)
open HeckeColengthLocalizedQuotientReading (localized_quotient_word_reads)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open StandardGaussianFiniteFolds (eval_numeral)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 500000

variable {k : ℕ}

/-- The bounded output reads as the sum of the input coordinates
times the decoded images of the same global basis. -/
theorem source_basis_word_reads {K : Type*} [CommRing K] {q : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue q e) →+* K) (d n W B : PTm k) (hq : 0 < termValue q e)
    (basis : Fin (termValue d e) → K)
    (images : Fin (termValue n e) → K)
    (hImage : ∀ i, images i = ∑ j : Fin (termValue d e),
      φ (((termValue B e / (termValue q e)^(j.val+termValue d e*i.val)) % termValue q e : ℕ)) * basis j) :
    readResidueVector φ (residueWordVector q d (sourceBasisWord q d n W B)) d basis =
      ∑ i : Fin (termValue n e), φ (((termValue W e / (termValue q e)^i.val) % termValue q e : ℕ)) * images i := by
  let qv := termValue q e
  let coeff (i : Fin (termValue n e)) : K := φ (((termValue W e / qv^i.val) % qv : ℕ))
  let img (i : Fin (termValue n e)) (j : Fin (termValue d e)) : K :=
    φ (((termValue B e / qv^(j.val+termValue d e*i.val)) % qv : ℕ))
  unfold readResidueVector
  calc
    _ = ∑ j : Fin (termValue d e), (∑ i : Fin (termValue n e), coeff i * img i j) * basis j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      have read := read_source_basis_word_digit q d n W B (num j.val) e hq
        (by simpa only [eval_numeral] using j.isLt)
      rw [read_digit _ _ _ e hq, eval_numeral] at read
      rw [read_residue_word_vector_at _ _ _ e hq, read, ZMod.natCast_mod, Nat.cast_sum, map_sum,
        ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_mul, map_mul]
    _ = ∑ j : Fin (termValue d e), ∑ i : Fin (termValue n e), (coeff i * img i j) * basis j := by
      simp_rw [Finset.sum_mul]
    _ = ∑ i : Fin (termValue n e), ∑ j : Fin (termValue d e), (coeff i * img i j) * basis j :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hImage i, Finset.mul_sum]
      simp only [img, coeff, qv, _root_.mul_assoc]

/-- Compute a localized coefficient directly from its two global
coordinate words and the table of global basis images. -/
def localizedQuotientFromBasis (P C n D A B : PTm k) : PTm k :=
  localizedQuotientWord P C (sourceBasisWord (modulus P) (width P) n D B)
    (sourceBasisWord (modulus P) (width P) n A B)

ipra_subst localizedQuotientFromBasis [subst_localizedQuotientWord, subst_sourceBasisWord, subst_fstT, subst_sndT]

/-- The global integral basis evaluation followed by bounded local
division returns the original localized source value. -/
theorem localized_quotient_from_basis_reads {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C n D A B : PTm k)
    (hq : 1 < termValue (modulus P) e) (basis : Fin (termValue (width P) e) → K)
    (coordinates : Function.Bijective
      (fun u : Fin (termValue (width P) e) → ZMod (termValue (modulus P) e) =>
        ∑ l, φ (u l) * basis l))
    (hTable : ∀ i j, basis i * basis j = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) e) * basis l)
    (images : Fin (termValue n e) → K)
    (hImage : ∀ i, images i = ∑ j : Fin (termValue (width P) e),
      φ (((termValue B e / (termValue (modulus P) e)^(j.val+termValue (width P) e*i.val)) %
        termValue (modulus P) e : ℕ)) * basis j)
    (x : K)
    (source :
      let eval (W : PTm k) := ∑ i : Fin (termValue n e),
        φ (((termValue W e / (termValue (modulus P) e)^i.val) % termValue (modulus P) e : ℕ)) * images i
      IsUnit (eval D) ∧ eval D * x = eval A) :
    let W := localizedQuotientFromBasis P C n D A B
    termValue W e < (termValue (modulus P) e)^termValue (width P) e ∧
      readResidueVector φ (wordVector P W) (width P) basis = x := by
  let q := modulus P
  let d := width P
  let den := sourceBasisWord q d n D B
  let num := sourceBasisWord q d n A B
  have hD := source_basis_word_reads φ d n D B (Nat.zero_lt_of_lt hq) basis images hImage
  have hA := source_basis_word_reads φ d n A B (Nat.zero_lt_of_lt hq) basis images hImage
  exact localized_quotient_word_reads φ C den num hq basis coordinates hTable
    (hD.symm ▸ source.1) x (by simpa only [wordVector, den, num, q, d, hD, hA] using source.2)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSourceBasisReading
