import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageOrbitLabelReading
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageScalarDetReading

/-! The actual weighted one-monomial dual matrix uses the original
ordered tensor basis and the original one-copy incidence. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageDualReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthAverageComputedTrace (orbitTraceScalarPacket orbitTraceWorkingPrecision orbit_trace_scalar_packet_fields)
open HeckeColengthAverageDualMatrix (monomialDualMatrix monomial_dual_matrix_at)
open HeckeColengthAverageMomentWeight (momentProfile momentWeight)
open HeckeColengthAverageMonomialReading (MomentMonomials momentMonomialEquiv moment_monomial_equiv_reads)
open HeckeColengthAverageOrbitIncidence (orbitIncidenceBit)
open HeckeColengthAverageOrbitLabelReading (orbitRowLabel)
open HeckeColengthAverageOrbitWords (orbitWordIncidence orbit_word_incidence_reads)
open HeckeColengthAverageScalarDetReading (average_scalar_unit_reads scalarTraceMatrix)
open HeckeColengthExponentWords (exponentCount exponentWords)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPivotMatrix (unitVector)
open StandardArithmetic (holds_lt eval_mul eval_rem)
open StandardGaussianFiniteFolds (eval_numeral)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 640000

variable {k : ℕ}

/-- The decoded coordinate of the original unsigned tensor orbit incidence. -/
noncomputable def tensorOrbitBit {K d : ℕ} (τ : Fin K → ℕ) (i j : Fin d → Fin K)
    (γ : Fin K × Fin K →₀ ℕ) : ℕ :=
  if (∀ z, (∑ l : Fin d, Finsupp.single (j l, i l) (1 : ℕ)) z = γ z) ∧
    (∀ l : Fin d, τ (i l) = τ (j l)) then 1 else 0

private theorem live_orbit_incidence_reads (K d r : PTm k) (e : Fin k → ℕ) (hK : 1 < termValue K e)
    (i j : Fin (termValue (pw K d) e)) (m : Fin (termValue (exponentCount (momentProfile K d)) e)) :
    let I : PTm k := num i.val
    let J : PTm k := num j.val
    let M := entry (exponentWords (momentProfile K d)) (num m.val)
    let τ (b : Fin (termValue K e)) := if b.val < termValue r e then 0 else 1
    termValue (orbitWordIncidence K d r I J M) e =
      tensorOrbitBit τ (orbitRowLabel K d e hK i) (orbitRowLabel K d e hK j) (momentMonomialEquiv K d e m).val := by
  intro I J M τ
  have hK' : 0 < termValue K e := by omega
  let bit := orbitWordIncidence K d r I J M
  have binary : termValue bit e = 0 ∨ termValue bit e = 1 := by
    have proof : ([] : List (Fm PTm k)) ⊢[PRAAx] (bit ≐ zero) ⋎ (bit ≐ one) := by
      unfold bit orbitWordIncidence orbitIncidenceBit
      exact LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases _ _
    have read := naturalTerms_sound proof e (by simp)
    change termValue bit e = termValue (zero : PTm k) e ∨ termValue bit e = termValue (one : PTm k) e at read
    rwa [show termValue (zero : PTm k) e = 0 from rfl, show termValue (one : PTm k) e = 1 from eval_numeral 1 e] at read
  let γ := (momentMonomialEquiv K d e m).val
  let i' := orbitRowLabel K d e hK i
  let j' := orbitRowLabel K d e hK j
  let decode (X : PTm k) (l : Fin (termValue d e)) : Fin (termValue K e) :=
    ⟨(termValue X e / (termValue K e)^l.val) % termValue K e, Nat.mod_lt _ hK'⟩
  have decI (l : Fin (termValue d e)) : decode I l = i' l := by
    apply Fin.ext
    change (termValue I e / (termValue K e)^l.val) % termValue K e = (i.val / (termValue K e)^l.val) % termValue K e
    simp only [I, eval_numeral]
  have decJ (l : Fin (termValue d e)) : decode J l = j' l := by
    apply Fin.ext
    change (termValue J e / (termValue K e)^l.val) % termValue K e = (j.val / (termValue K e)^l.val) % termValue K e
    simp only [J, eval_numeral]
  have read := orbit_word_incidence_reads K d r I J M e hK'
  change termValue bit e = 1 ↔ (∀ z : Fin (termValue K e) × Fin (termValue K e),
    (∑ l : Fin (termValue d e), Finsupp.single (decode J l, decode I l) (1 : ℕ)) z =
      (termValue M e / (termValue d e+2)^(finProdFinEquiv z).val) % (termValue d e+2)) ∧
    ∀ l, τ (decode I l) = τ (decode J l) at read
  simp only [decI, decJ, ← show ∀ z, γ z =
    (termValue M e / (termValue d e+2)^(finProdFinEquiv z).val) % (termValue d e+2) from moment_monomial_equiv_reads K d e m] at read
  unfold tensorOrbitBit
  split
  · exact read.mpr ‹_›
  · exact binary.resolve_right (fun one => ‹¬_› (read.mp one))

/-- The coefficient of the actual programmed dual action on a selected
source monomial is its original block incidence times its computed moment weight. -/
theorem average_dual_cell_matches_source (p K d r f c : PTm k) (e : Fin k → ℕ)
    (hK : 1 < termValue K e) (i j : Fin (termValue (pw K d) e))
    (m : Fin (termValue (exponentCount (momentProfile K d)) e))
    (hq : 1 < termValue (modulus (orbitTraceScalarPacket p K d c)) e) :
    let R := orbitTraceScalarPacket p K d c
    let q := modulus R
    let h := orbitTraceWorkingPrecision K d c
    let τ (b : Fin (termValue K e)) := if b.val < termValue r e then 0 else 1
    let η := termValue (momentWeight K d (num m.val) p h f) e
    scalarTraceMatrix (q := q) (monomialDualMatrix R K d r p h f (num m.val)) (pw K d) (pw K d) e i j =
      (η * tensorOrbitBit τ (orbitRowLabel K d e hK i) (orbitRowLabel K d e hK j)
        (momentMonomialEquiv K d e m).val : ℕ) := by
  intro R q h τ η
  let E := monomialDualMatrix R K d r p h f (num m.val)
  let I : PTm k := num i.val
  let J : PTm k := num j.val
  let M := entry (exponentWords (momentProfile K d)) (num m.val)
  let W := momentWeight K d (num m.val) p h f
  let D := width R
  have readD : termValue D e = 1 := by
    have read := (orbit_trace_scalar_packet_fields (Γ := []) p K d c).andE₂.andE₁
    exact (StandardArithmetic.eval_eq e read).trans (eval_numeral 1 e)
  have hi := (holds_lt I (pw K d) e).2 (by simpa only [I, eval_numeral] using i.isLt)
  have hj := (holds_lt J (pw K d) e).2 (by simpa only [J, eval_numeral] using j.isLt)
  have hl := (holds_lt zero D e).2 (by rw [show termValue (zero : PTm k) e = 0 from rfl, readD]; decide)
  let Δ := [lt zero D, lt J (pw K d), lt I (pw K d)]
  have proof := monomial_dual_matrix_at (Γ := Δ) R K d r p h f (num m.val) I J zero
    Prf.hyp0.wk.wk Prf.hyp0.wk Prf.hyp0
  have read : termValue (entry (cell E I J) zero) e =
      termValue (rem ((W * orbitWordIncidence K d r I J M) * entry (unitVector R) zero) q) e :=
    naturalTerms_sound proof e (by simp [Δ, hi, hj, hl])
  have unit : termValue (entry (unitVector R) zero) e = 1 := average_scalar_unit_reads p K d c e hq
  have orbit := live_orbit_incidence_reads K d r e hK i j m
  change termValue (orbitWordIncidence K d r I J M) e = _ at orbit
  change (termValue (entry (cell E I J) zero) e : ZMod (termValue q e)) = _
  rw [read, eval_rem _ _ e (Nat.zero_lt_of_lt hq), ZMod.natCast_mod, eval_mul, eval_mul, unit, Nat.mul_one, orbit]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageDualReading
