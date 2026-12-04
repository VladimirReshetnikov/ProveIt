import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthLocalizedQuotient

/-!
# Read the localized source quotient in its realized basis
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthLocalizedQuotientReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA
  (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open StandardArithmetic (eval_eq_single holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthResidueAlgebra
  (productVector product_vector_at readResidueVector product_vector_reads_mul)
open HeckeColengthSelectedDeterminant (read_residue_word_vector_at)
open HeckeColengthQuotientWitness (quotientProduct read_vector_agreement)
open HeckeColengthQuotientSearch (quotientBound read_quotient_bound exists_quotient_word)
open HeckeColengthLocalizedQuotient
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open TerminalJetResidueProducts (eval_product_coordinate)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {k : ℕ}

/-- The same bounded test recognizes the localized quotient equation
once the basis realizes the original multiplication tensor. -/
theorem localized_equation_bit_iff {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C D A W : PTm k)
    (hq : 0 < termValue (modulus P) e) (basis : Fin (termValue (width P) e) → K)
    (independent : Function.Injective
      (fun u : Fin (termValue (width P) e) → ZMod (termValue (modulus P) e) =>
        ∑ l, φ (u l) * basis l))
    (hTable : ∀ i j, basis i * basis j = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) e) *
        basis l) :
    termValue (localizedEquationBit P C D A W) e = 1 ↔
      readResidueVector φ (wordVector P D) (width P) basis *
        readResidueVector φ (wordVector P W) (width P) basis =
          readResidueVector φ (wordVector P A) (width P) basis := by
  unfold localizedEquationBit
  rw [read_vector_agreement (localizedProduct P C D W) (wordVector P A) (width P) e,
    ← product_vector_reads_mul φ (productTable P C) (width P) (wordVector P D) (wordVector P W)
      hq basis hTable]
  constructor
  · intro h
    unfold readResidueVector
    simp_rw [h]
  · intro h
    let L := localizedProduct P C D W
    let R := wordVector P A
    let q := termValue (modulus P) e
    let left (l : Fin (termValue (width P) e)) : ZMod q := termValue (entry L (num l.val)) e
    let right (l : Fin (termValue (width P) e)) : ZMod q := termValue (entry R (num l.val)) e
    have eq : left = right := independent h
    intro l
    have hL : termValue (entry L (num l.val)) e < q := by
      change termValue (entry (productVector (modulus P) (productTable P C) (width P)
        (wordVector P D) (wordVector P W)) (num l.val)) e < q
      rw [eval_eq_single e ((holds_lt _ _ e).2 (by simpa only [eval_numeral] using l.isLt))
        (product_vector_at _ _ _ _ _ (num l.val) Prf.hyp0),
        eval_product_coordinate _ _ _ _ _ _ e hq]
      exact Nat.mod_lt _ hq
    have hR : termValue (entry R (num l.val)) e < q := by
      dsimp only [R]
      rw [read_residue_word_vector_at _ _ _ e hq]
      exact Nat.mod_lt _ hq
    have same := congrArg ZMod.val (congrFun eq l)
    simpa only [left, right, ZMod.val_cast_of_lt hL, ZMod.val_cast_of_lt hR] using same

/-- A source numerator and its unit denominator determine the
word actually selected by the bounded evaluator. -/
theorem localized_quotient_word_reads {K : Type*} [CommRing K] {P : PTm k} {e : Fin k → ℕ}
    (φ : ZMod (termValue (modulus P) e) →+* K) (C D A : PTm k)
    (hq : 1 < termValue (modulus P) e) (basis : Fin (termValue (width P) e) → K)
    (coordinates : Function.Bijective
      (fun u : Fin (termValue (width P) e) → ZMod (termValue (modulus P) e) =>
        ∑ l, φ (u l) * basis l))
    (hTable : ∀ i j, basis i * basis j = ∑ l : Fin (termValue (width P) e),
      φ (termValue (basisProductEntry (productTable P C) (num i.val) (num j.val) (num l.val)) e) *
        basis l)
    (unit : IsUnit (readResidueVector φ (wordVector P D) (width P) basis)) (x : K)
    (hSource : readResidueVector φ (wordVector P D) (width P) basis * x =
      readResidueVector φ (wordVector P A) (width P) basis) :
    let W := localizedQuotientWord P C D A
    termValue W e < (termValue (modulus P) e)^termValue (width P) e ∧
      readResidueVector φ (wordVector P W) (width P) basis = x := by
  let result := localizedQuotientWord P C D A
  let test := localizedEquationBit P C D A
  let bound := quotientBound P
  have qpos := Nat.zero_lt_of_lt hq
  obtain ⟨v, hv⟩ := coordinates.surjective x
  obtain ⟨w, hw, hword⟩ := exists_quotient_word P e hq v
  have read : readResidueVector φ (wordVector P (num w)) (width P) basis = x := by
    unfold readResidueVector
    simp_rw [hword]
    exact hv
  have pass : termValue (test (num w)) e = 1 :=
    (localized_equation_bit_iff φ C D A _ qpos basis coordinates.injective hTable).2 (by
      rwa [read])
  let Δ := [test (num w) ≐ one, lt (num w) bound]
  have hp : naturalTerms.Holds (test (num w) ≐ one) e := pass.trans (eval_numeral 1 e).symm
  have hb := (holds_lt (num w) bound e).2 (by simpa only [bound, eval_numeral, read_quotient_bound] using hw)
  have objectBound := localized_quotient_word_of_witness (Γ := Δ) P C D A (num w) Prf.hyp0.wk Prf.hyp0
  have facts : ∀ H ∈ Δ, naturalTerms.Holds H e := by simp [Δ, hp, hb]
  have found := (holds_lt result bound e).1 (naturalTerms_sound objectBound e facts)
  have objectPass := localized_quotient_word_passes P C D A objectBound
  have passResult := (naturalTerms_sound objectPass e facts).trans (eval_numeral 1 e)
  have evalResult := (localized_equation_bit_iff φ C D A result qpos basis coordinates.injective hTable).1 passResult
  exact ⟨by simpa only [bound, read_quotient_bound] using found,
    unit.mul_left_cancel (evalResult.trans hSource.symm)⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthLocalizedQuotientReading
