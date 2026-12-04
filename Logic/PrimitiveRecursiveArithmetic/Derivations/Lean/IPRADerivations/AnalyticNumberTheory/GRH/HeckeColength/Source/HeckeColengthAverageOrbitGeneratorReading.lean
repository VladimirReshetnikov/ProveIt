import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageOrbitGenerators

/-! Read every generated orbit-table entry as its original padded source
predicate, including the exact retained generic-matrix word. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageOrbitGeneratorReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthAverageMomentWeight (momentProfile)
open HeckeColengthAverageOrbitGenerators (largeTensorWeightBit large_tensor_weight_reads
  orbitGeneratorMatrix orbit_generator_matrix_at)
open HeckeColengthAverageOrbitIncidence (orbitIncidenceBit)
open HeckeColengthAverageOrbitWords (orbitWordIncidence orbit_word_incidence_reads)
open HeckeColengthExponentWords (exponentCount exponentWords)
open StandardArithmetic (holds_lt eval_mul)
open StandardGaussianFiniteFolds (eval_numeral)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 520000

variable {k : ℕ}

private theorem indicator_of_binary (s : ℕ) (P : Prop) [Decidable P]
    (cases : s = 0 ∨ s = 1) (reads : s = 1 ↔ P) : s = if P then 1 else 0 := by
  by_cases h : P
  · simpa only [if_pos h] using reads.mpr h
  · rcases cases with hz | hOne
    · simpa only [if_neg h] using hz
    · exact False.elim (h (reads.mp hOne))

/-- The actual table entry is zero for an ineligible tensor column,
and otherwise is the desired original orbit coefficient. -/
theorem average_orbit_generator_cell_reads (K d a r t I w : PTm k) (e : Fin k → ℕ)
    (hK : 0 < termValue K e)
    (hI : termValue I e < termValue (pw K d) e)
    (hw : termValue w e < termValue (pw K d * exponentCount (momentProfile K d)) e) :
    let P := momentProfile K d
    let n := exponentCount P
    let J := quo w n
    let M := entry (exponentWords P) (rem w n)
    let K' := termValue K e
    let d' := termValue d e
    let decode (X : PTm k) (j : Fin d') : Fin K' :=
      ⟨(termValue X e / K'^j.val) % K', Nat.mod_lt _ hK⟩
    let τ (i : Fin K') : ℕ := if i.val < termValue r e then 0 else 1
    let exp (z : Fin K' × Fin K') : ℕ := (termValue M e / (d'+2)^(finProdFinEquiv z).val) % (d'+2)
    let ρ (i : Fin K') : ℤ := (if i.val = termValue r e then 1 else 0) - (if i.val = termValue a e then 1 else 0)
    termValue (cell (orbitGeneratorMatrix K d a r t) I w) e =
      if (termValue t e : ℤ) < ∑ j : Fin d', ρ (decode J j) ∧
        (∀ z, (∑ j : Fin d', Finsupp.single (decode J j, decode I j) (1 : ℕ)) z = exp z) ∧
        (∀ j : Fin d', τ (decode I j) = τ (decode J j)) then 1 else 0 := by
  intro P n J M K' d' decode τ exp ρ
  let eligible : Prop := (termValue t e : ℤ) < ∑ j : Fin d', ρ (decode J j)
  let hasEntry : Prop := (∀ z, (∑ j : Fin d', Finsupp.single (decode J j, decode I j) (1 : ℕ)) z = exp z) ∧
    (∀ j : Fin d', τ (decode I j) = τ (decode J j))
  let weight := largeTensorWeightBit K d a r t J
  let incidence := orbitWordIncidence K d r I J M
  have openCell : ([] : List (Fm PTm k)) ⊢[PRAAx] lt I (pw K d) ⟶
      lt w (pw K d * exponentCount P) ⟶ cell (orbitGeneratorMatrix K d a r t) I w ≐ weight*incidence :=
    .impI (.impI (orbit_generator_matrix_at K d a r t I w Prf.hyp1 Prf.hyp0))
  have value : termValue (cell (orbitGeneratorMatrix K d a r t) I w) e = termValue (weight*incidence) e :=
    naturalTerms_sound openCell e (by simp) ((holds_lt _ _ e).2 hI) ((holds_lt _ _ e).2 hw)
  have binaryW : termValue weight e = 0 ∨ termValue weight e = 1 := by
    have formal : ([] : List (Fm PTm k)) ⊢[PRAAx] (weight ≐ zero) ⋎ (weight ≐ one) := Common.eqb_zero_or_one _ _
    have h := naturalTerms_sound formal e (by simp)
    change termValue weight e = termValue (zero : PTm k) e ∨ termValue weight e = termValue (one : PTm k) e at h
    rwa [show termValue (zero : PTm k) e = 0 from rfl, show termValue (one : PTm k) e = 1 from eval_numeral 1 e] at h
  have binaryI : termValue incidence e = 0 ∨ termValue incidence e = 1 := by
    have formal : ([] : List (Fm PTm k)) ⊢[PRAAx] (incidence ≐ zero) ⋎ (incidence ≐ one) := by
      unfold incidence orbitWordIncidence orbitIncidenceBit
      exact LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases _ _
    have h := naturalTerms_sound formal e (by simp)
    change termValue incidence e = termValue (zero : PTm k) e ∨ termValue incidence e = termValue (one : PTm k) e at h
    rwa [show termValue (zero : PTm k) e = 0 from rfl, show termValue (one : PTm k) e = 1 from eval_numeral 1 e] at h
  have readW : termValue weight e = 1 ↔ eligible := large_tensor_weight_reads K d a r t J e hK
  have readI : termValue incidence e = 1 ↔ hasEntry := orbit_word_incidence_reads K d r I J M e hK
  classical
  change termValue _ e = if eligible ∧ hasEntry then 1 else 0
  rw [value, eval_mul, indicator_of_binary _ eligible binaryW readW, indicator_of_binary _ hasEntry binaryI readI]
  by_cases hW : eligible <;> by_cases hE : hasEntry <;> simp [hW, hE]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageOrbitGeneratorReading
