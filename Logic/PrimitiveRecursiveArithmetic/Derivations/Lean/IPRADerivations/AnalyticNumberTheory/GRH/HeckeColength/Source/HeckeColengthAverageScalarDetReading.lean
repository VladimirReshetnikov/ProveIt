import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageComputedTrace

/-! Read the actual rank-one trace determinant in its scalar residue ring. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageScalarDetReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound (factorial)
open HeckeColengthAverageComputedTrace (orbitTraceScalarPacket orbitTraceWorkingPrecision orbit_trace_scalar_packet_fields)
open HeckeColengthPackedMinor (modulus width unitWord read_digit)
open HeckeColengthPackedProducts (productTable packedProductDigit product_table_coordinate_at)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthResidueAlgebra (readResidueVector)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open HeckeColengthResidueDeterminant (residueDeterminant residueMatrix residue_determinant_reads_det)
open HeckeColengthSelectedDeterminant (read_residue_word_vector_at)
open StandardArithmetic (eval_eq_single holds_lt eval_add eval_mul eval_pw eval_succ eval_factF)
open StandardGaussianFiniteFolds (eval_numeral)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 510000

variable {k : ℕ}

/-- The working modulus pays exactly the programmed ambient factorial
bound in addition to the destination scalar precision. -/
theorem average_scalar_modulus_reads (p K d c : PTm k) (e : Fin k → ℕ) :
    termValue (modulus (orbitTraceScalarPacket p K d c)) e =
      (termValue p e)^(termValue c e + ((termValue K e)^(termValue d e)).factorial + 1) := by
  have fields := orbit_trace_scalar_packet_fields (Γ := []) p K d c
  rw [StandardArithmetic.eval_eq e fields.andE₁, eval_pw, orbitTraceWorkingPrecision, eval_add, eval_succ,
    factorial, eval_factF, eval_pw, Nat.add_assoc]

private theorem scalar_trace_vector_read (q D A : PTm k) (e : Fin k → ℕ) (hD : termValue D e = 1) :
    readResidueVector (RingHom.id (ZMod (termValue q e))) A D (fun _ => (1 : ZMod (termValue q e))) =
      (termValue (entry A zero) e : ZMod (termValue q e)) := by
  let i : Fin (termValue D e) := ⟨0, by omega⟩
  have unique (j : Fin (termValue D e)) : j = i := Fin.ext (by have h := j.isLt; dsimp [i]; omega)
  unfold readResidueVector
  rw [Finset.sum_eq_single i]
  · simp only [i, RingHom.id_apply, mul_one]
    rfl
  · intro j _ h
    exact False.elim (h (unique j))
  · exact fun h => False.elim (h (Finset.mem_univ i))

/-- The unit of the chosen scalar packet reads as the single residue
coordinate one at the actual working precision. -/
theorem average_scalar_unit_reads (p K d c : PTm k) (e : Fin k → ℕ)
    (hq : 1 < termValue (modulus (orbitTraceScalarPacket p K d c)) e) :
    termValue (entry (unitVector (orbitTraceScalarPacket p K d c)) zero) e = 1 := by
  let R := orbitTraceScalarPacket p K d c
  let q := modulus R
  let D := width R
  have fields := orbit_trace_scalar_packet_fields (Γ := []) p K d c
  have hD : termValue D e = 1 := (StandardArithmetic.eval_eq e fields.andE₂.andE₁).trans (eval_numeral 1 e)
  have hU : termValue (unitWord R) e = 1 := (StandardArithmetic.eval_eq e fields.andE₂.andE₂).trans (eval_numeral 1 e)
  have qLarge : 1 < termValue q e := hq
  have pos : 0 < termValue q e := by omega
  let z : Fin (termValue D e) := ⟨0, by omega⟩
  have u := read_residue_word_vector_at q D (unitWord R) e pos z
  change termValue (entry (unitVector R) zero) e = termValue (unitWord R) e / (termValue q e)^0 % termValue q e at u
  rw [u, hU, pow_zero, Nat.div_one, Nat.mod_eq_of_lt qLarge]

/-- The actual determinant coordinate in the generated scalar packet is
the determinant of those exact matrix coordinates over the same `ZMod`. -/
theorem average_scalar_determinant_reads (p K d c A n : PTm k) (e : Fin k → ℕ)
    (hq : 1 < termValue (modulus (orbitTraceScalarPacket p K d c)) e) :
    let R := orbitTraceScalarPacket p K d c
    let q := modulus R
    let D := width R
    let T := productTable R one
    let U := unitVector R
    let F := ZMod (termValue q e)
    let M : Matrix (Fin (termValue n e)) (Fin (termValue n e)) F := fun i j =>
      (termValue (entry (cell A (num i.val) (num j.val)) zero) e : F)
    (termValue (entry (residueDeterminant q T D U A n) zero) e : F) = M.det := by
  intro R q D T U F M
  have fields := orbit_trace_scalar_packet_fields (Γ := []) p K d c
  have hD : termValue D e = 1 := (StandardArithmetic.eval_eq e fields.andE₂.andE₁).trans (eval_numeral 1 e)
  have qLarge : 1 < termValue q e := hq
  have pos : 0 < termValue q e := by omega
  let b : Fin (termValue D e) → F := fun _ => 1
  let z : Fin (termValue D e) := ⟨0, by omega⟩
  have unique (j : Fin (termValue D e)) : j = z := Fin.ext (by have h := j.isLt; dsimp [z]; omega)
  have unit : readResidueVector (RingHom.id F) U D b = 1 := by
    rw [scalar_trace_vector_read q D U e hD]
    rw [average_scalar_unit_reads p K d c e hq, Nat.cast_one]
  have good : naturalTerms.Holds (lt (zero : PTm k) D) e := by
    exact (holds_lt zero D e).2 (by rw [show termValue (zero : PTm k) e = 0 from rfl, hD]; decide)
  have atTable := eval_eq_single e good
    (product_table_coordinate_at R one zero zero zero Prf.hyp0 Prf.hyp0 Prf.hyp0)
  have table00 : termValue (basisProductEntry T zero zero zero) e = 1 := by
    change termValue (basisProductEntry T zero zero zero) e = termValue (packedProductDigit R one zero zero zero) e at atTable
    rw [atTable, packedProductDigit, read_digit _ _ _ e pos]
    simp only [eval_add, eval_mul, show termValue (zero : PTm k) e = 0 from rfl,
      show termValue (one : PTm k) e = 1 from eval_numeral 1 e,
      Nat.mul_zero, Nat.zero_add, pow_zero, Nat.div_one, Nat.mod_eq_of_lt qLarge]
  have basisTable (i j : Fin (termValue D e)) : b i * b j =
      ∑ l : Fin (termValue D e), (RingHom.id F) (termValue (basisProductEntry T (num i.val) (num j.val) (num l.val)) e) * b l := by
    rw [unique i, unique j, Finset.sum_eq_single z]
    · change (1 : F) * 1 = (RingHom.id F) (termValue (basisProductEntry T zero zero zero) e) * 1
      rw [table00]
      simp
    · intro i _ hi
      exact False.elim (hi (unique i))
    · exact fun hi => False.elim (hi (Finset.mem_univ z))
  have h := residue_determinant_reads_det (RingHom.id F) T D U A n pos b basisTable unit
  have hM : residueMatrix (RingHom.id F) A n D b = M := by
    ext i j
    exact scalar_trace_vector_read q D (cell A (num i.val) (num j.val)) e hD
  rwa [scalar_trace_vector_read q D (residueDeterminant q T D U A n) e hD, hM] at h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageScalarDetReading
