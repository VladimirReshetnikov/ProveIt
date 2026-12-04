import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageScalarDetReading

/-! Read the actual searched determinant directly on the selected entries
of the same original generated orbit table. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageCandidateReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthAverageComputedTrace (orbitTraceScalarPacket orbit_trace_scalar_packet_fields)
open HeckeColengthAverageMomentWeight (momentProfile)
open HeckeColengthAverageOrbitGenerators (orbitGeneratorMatrix)
open HeckeColengthAverageOrbitMinorSearch (orbitMinorCandidateDet orbitMinorRows orbitMinorColumns)
open HeckeColengthAverageScalarDetReading (average_scalar_determinant_reads average_scalar_unit_reads)
open HeckeColengthAverageSelectedTrace (selectOrbitMinor select_orbit_minor_at packOrbitGenerators pack_orbit_generators_at)
open HeckeColengthExponentWords (exponentCount)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthResidueDeterminant (residueDeterminant)
open HeckeColengthResidueSums (scalarVector scalar_vector_at)
open HeckeColengthSelectedDeterminant (read_residue_word_vector_at)
open RuntimeDeterminantPermutationReading (eval_entry)
open StandardArithmetic (eval_eq_single holds_lt eval_rem eval_mul)
open StandardGaussianFiniteFolds (eval_numeral)

set_option autoImplicit false
set_option maxHeartbeats 610000

variable {k : ℕ}

/-- The determinant tested by the scalar search is the residue of the
ordinary determinant of the literal selected integer generator cells. -/
theorem average_orbit_candidate_det_reads (p K d a r t c n w : PTm k) (e : Fin k → ℕ)
    (hS : 0 < termValue (pw K d) e)
    (hC : 0 < termValue (pw K d * exponentCount (momentProfile K d)) e)
    (hq : 1 < termValue (modulus (orbitTraceScalarPacket p K d c)) e) :
    let R := orbitTraceScalarPacket p K d c
    let F := ZMod (termValue (modulus R) e)
    let rows := orbitMinorRows K d n w
    let cols := orbitMinorColumns K d n w
    let G := orbitGeneratorMatrix K d a r t
    let M : Matrix (Fin (termValue n e)) (Fin (termValue n e)) F := fun i j =>
      (termValue (cell G (entry rows (num i.val)) (entry cols (num j.val))) e : F)
    (termValue (orbitMinorCandidateDet R one K d a r t n w) e : F) = M.det := by
  intro R F rows cols G M
  let q := modulus R
  let D := width R
  let U := unitVector R
  let s := pw K d
  let u := s * exponentCount (momentProfile K d)
  let Packed := packOrbitGenerators R G s u
  let A := selectOrbitMinor Packed rows cols n
  let M' : Matrix (Fin (termValue n e)) (Fin (termValue n e)) F := fun i j =>
    (termValue (entry (cell A (num i.val) (num j.val)) zero) e : F)
  have det := average_scalar_determinant_reads p K d c A n e hq
  change (termValue (entry (residueDeterminant q (productTable R one) D U A n) zero) e : F) = M'.det at det
  change (termValue (entry (residueDeterminant q (productTable R one) D U A n) zero) e : F) = M.det
  refine det.trans (congrArg Matrix.det ?_)
  ext i j
  let I : PTm k := num i.val
  let J : PTm k := num j.val
  let i' := entry rows I
  let j' := entry cols J
  let a' := cell G i' j'
  have inI := (holds_lt I n e).2 (by simpa only [I, eval_numeral] using i.isLt)
  have inJ := (holds_lt J n e).2 (by simpa only [J, eval_numeral] using j.isLt)
  have selection : ([] : List (Fm PTm k)) ⊢[PRAAx] lt I n ⟶ lt J n ⟶ cell A I J ≐ cell Packed i' j' :=
    .impI (.impI (select_orbit_minor_at Packed rows cols n I J Prf.hyp1 Prf.hyp0))
  have selected : termValue (cell A I J) e = termValue (cell Packed i' j') e :=
    naturalTerms_sound selection e (by simp) inI inJ
  have liveRow : termValue i' e < termValue s e := by
    have read := read_residue_word_vector_at s n (rem w (pw s n)) e hS i
    change termValue i' e = _ at read
    rw [read]
    exact Nat.mod_lt _ hS
  have liveCol : termValue j' e < termValue u e := by
    have read := read_residue_word_vector_at u n (quo w (pw s n)) e hC j
    change termValue j' e = _ at read
    rw [read]
    exact Nat.mod_lt _ hC
  have packing : ([] : List (Fm PTm k)) ⊢[PRAAx] lt i' s ⟶ lt j' u ⟶
      cell Packed i' j' ≐ scalarVector q D a' U :=
    .impI (.impI (pack_orbit_generators_at R G s u i' j' Prf.hyp1 Prf.hyp0))
  have packed : termValue (cell Packed i' j') e = termValue (scalarVector q D a' U) e :=
    naturalTerms_sound packing e (by simp) ((holds_lt _ _ e).2 liveRow) ((holds_lt _ _ e).2 liveCol)
  have first : termValue (entry (cell A I J) zero) e = termValue (entry (scalarVector q D a' U) zero) e := by
    simp only [eval_entry, selected, packed]
  have fields := orbit_trace_scalar_packet_fields (Γ := []) p K d c
  have hD : termValue D e = 1 := (StandardArithmetic.eval_eq e fields.andE₂.andE₁).trans (eval_numeral 1 e)
  have liveDigit := (holds_lt zero D e).2 (by rw [show termValue (zero : PTm k) e = 0 from rfl, hD]; decide)
  have coordinate := eval_eq_single e liveDigit (scalar_vector_at q D a' U zero Prf.hyp0)
  have qPos : 0 < termValue q e := Nat.zero_lt_of_lt hq
  change (termValue (entry (cell A I J) zero) e : F) = (termValue a' e : F)
  rw [first, coordinate, eval_rem _ _ e qPos, eval_mul, average_scalar_unit_reads p K d c e hq, Nat.mul_one, ZMod.natCast_mod]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageCandidateReading
