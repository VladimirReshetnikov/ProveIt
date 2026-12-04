import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageComputedTrace
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthRectangularQuotientReading

/-! Read the actual rank-one trace determinant in its scalar residue ring. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageScalarDetReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel)
open LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound (factorial)
open HeckeColengthAverageComputedTrace (orbitTraceScalarPacket orbitTraceWorkingPrecision orbit_trace_scalar_packet_fields)
open HeckeColengthAverageTraceNumerator (orbitTraceNumerator orbit_trace_numerator_reads replaceActionColumn
  replace_action_column_at)
open HeckeColengthRectangularQuotientReading (readRectangularResidueMatrix read_rectangular_residue_product)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect)
open HeckeColengthPackedMinor (modulus width unitWord read_digit)
open HeckeColengthPackedProducts (productTable packedProductDigit product_table_coordinate_at)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthResidueAlgebra (readResidueVector)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open HeckeColengthResidueDeterminant (residueDeterminant residueMatrix residue_determinant_reads_det)
open HeckeColengthSelectedDeterminant (read_residue_word_vector_at)
open StandardArithmetic (eval_eq_single holds_lt eval_add eval_mul eval_pw eval_succ eval_factF eval_monus)
open StandardEuclideanReading (eval_eqb)
open RuntimeDeterminantPermutationReading (eval_entry)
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

private theorem scalar_trace_width_read (p K d c : PTm k) (e : Fin k → ℕ) :
    termValue (width (orbitTraceScalarPacket p K d c)) e = 1 := by
  have fields := orbit_trace_scalar_packet_fields (Γ := []) p K d c
  exact (StandardArithmetic.eval_eq e fields.andE₂.andE₁).trans (eval_numeral 1 e)

private theorem scalar_trace_basis_table (p K d c : PTm k) (e : Fin k → ℕ)
    (hq : 1 < termValue (modulus (orbitTraceScalarPacket p K d c)) e) :
    let R := orbitTraceScalarPacket p K d c
    let q := modulus R
    let D := width R
    let T := productTable R one
    let F := ZMod (termValue q e)
    let b : Fin (termValue D e) → F := fun _ => 1
    ∀ i j, b i * b j = ∑ l : Fin (termValue D e),
      (RingHom.id F) (termValue (basisProductEntry T (num i.val) (num j.val) (num l.val)) e) * b l := by
  intro R q D T F b
  have hD : termValue D e = 1 := scalar_trace_width_read p K d c e
  have pos : 0 < termValue q e := Nat.zero_lt_of_lt hq
  let z : Fin (termValue D e) := ⟨0, by omega⟩
  have unique (j : Fin (termValue D e)) : j = z := Fin.ext (by have h := j.isLt; dsimp [z]; omega)
  have good : naturalTerms.Holds (lt (zero : PTm k) D) e := by
    exact (holds_lt zero D e).2 (by rw [show termValue (zero : PTm k) e = 0 from rfl, hD]; decide)
  have atTable := eval_eq_single e good
    (product_table_coordinate_at R one zero zero zero Prf.hyp0 Prf.hyp0 Prf.hyp0)
  have table00 : termValue (basisProductEntry T zero zero zero) e = 1 := by
    change termValue (basisProductEntry T zero zero zero) e = termValue (packedProductDigit R one zero zero zero) e at atTable
    rw [atTable, packedProductDigit, read_digit _ _ _ e pos]
    simp only [eval_add, eval_mul, show termValue (zero : PTm k) e = 0 from rfl,
      show termValue (one : PTm k) e = 1 from eval_numeral 1 e,
      Nat.mul_zero, Nat.zero_add, pow_zero, Nat.div_one]
    exact Nat.mod_eq_of_lt (show 1 < termValue q e from hq)
  intro i j
  rw [unique i, unique j, Finset.sum_eq_single z]
  · change (1 : F) * 1 = (RingHom.id F) (termValue (basisProductEntry T zero zero zero) e) * 1
    rw [table00]
    simp
  · intro i _ hi
    exact False.elim (hi (unique i))
  · exact fun hi => False.elim (hi (Finset.mem_univ z))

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
  have hD : termValue D e = 1 := scalar_trace_width_read p K d c e
  have pos : 0 < termValue q e := Nat.zero_lt_of_lt hq
  let b : Fin (termValue D e) → F := fun _ => 1
  have unit : readResidueVector (RingHom.id F) U D b = 1 := by
    rw [scalar_trace_vector_read q D U e hD]
    rw [average_scalar_unit_reads p K d c e hq, Nat.cast_one]
  have basisTable := scalar_trace_basis_table p K d c e hq
  have h := residue_determinant_reads_det (RingHom.id F) T D U A n pos b basisTable unit
  have hM : residueMatrix (RingHom.id F) A n D b = M := by
    ext i j
    exact scalar_trace_vector_read q D (cell A (num i.val) (num j.val)) e hD
  rwa [scalar_trace_vector_read q D (residueDeterminant q T D U A n) e hD, hM] at h


/-- The scalar matrix stored in the single coordinate of the averaging packet. -/
def scalarTraceMatrix {q : PTm k} (A n r : PTm k) (e : Fin k → ℕ) :
    Matrix (Fin (termValue n e)) (Fin (termValue r e)) (ZMod (termValue q e)) := fun i j =>
  (termValue (entry (cell A (num i.val) (num j.val)) zero) e : ZMod (termValue q e))

/-- The programmed scalar action reads as ordinary multiplication of
its actual dual and orbit generator matrices. -/
theorem average_scalar_rectangular_product_reads (p K d c E G s u : PTm k) (e : Fin k → ℕ)
    (hq : 1 < termValue (modulus (orbitTraceScalarPacket p K d c)) e) :
    let R := orbitTraceScalarPacket p K d c
    let q := modulus R
    scalarTraceMatrix (q := q) (residueMatrixProductRect R one E G s u) s u e =
      scalarTraceMatrix (q := q) E s s e * scalarTraceMatrix (q := q) G s u e := by
  intro R q
  let F := ZMod (termValue q e)
  let D := width R
  let b : Fin (termValue D e) → F := fun _ => 1
  have same (A n r : PTm k) : readRectangularResidueMatrix (RingHom.id F) A n r D b =
      scalarTraceMatrix (q := q) A n r e := by
    ext i j
    exact scalar_trace_vector_read q D (cell A (num i.val) (num j.val)) e (scalar_trace_width_read p K d c e)
  have product := read_rectangular_residue_product (P := R) (RingHom.id F) one E G s u
    (Nat.zero_lt_of_lt hq) b (scalar_trace_basis_table p K d c e hq)
  change readRectangularResidueMatrix (RingHom.id F) _ s u D b =
    readRectangularResidueMatrix (RingHom.id F) E s s D b * readRectangularResidueMatrix (RingHom.id F) G s u D b at product
  simpa only [same] using product

/-- Evaluate the actual programmed Cramer fold over the working scalar
residue ring, replacing exactly the designated column in each summand. -/
theorem average_scalar_cramer_reads (p K d c A C n : PTm k) (e : Fin k → ℕ)
    (hq : 1 < termValue (modulus (orbitTraceScalarPacket p K d c)) e) :
    let R := orbitTraceScalarPacket p K d c
    let q := modulus R
    let D := width R
    let T := productTable R one
    let U := unitVector R
    let B := scalarTraceMatrix (q := q) A n n e
    let E := scalarTraceMatrix (q := q) C n n e
    (termValue (orbitTraceNumerator q T D U A C n zero) e : ZMod (termValue q e)) =
      ∑ j : Fin (termValue n e), (B.updateCol j (E.col j)).det := by
  intro R q D T U B E
  rw [orbit_trace_numerator_reads _ _ _ _ _ _ _ _ e (Nat.zero_lt_of_lt hq), ZMod.natCast_mod, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have determinant := average_scalar_determinant_reads p K d c (replaceActionColumn A C n (num j.val)) n e hq
  change _ = (scalarTraceMatrix (q := q) (replaceActionColumn A C n (num j.val)) n n e).det at determinant
  rw [determinant]
  congr 1
  ext i l
  let I : PTm k := num i.val
  let L : PTm k := num l.val
  let J : PTm k := num j.val
  have hi := (holds_lt I n e).2 (by simpa only [I, eval_numeral] using i.isLt)
  have hl := (holds_lt L n e).2 (by simpa only [L, eval_numeral] using l.isLt)
  let Δ := [lt L n, lt I n]
  have proof := entry_congr (replace_action_column_at (Γ := Δ) A C n J I L Prf.hyp1 Prf.hyp0) (.eqRefl zero)
  have transport : termValue (entry (cell (replaceActionColumn A C n J) I L) zero) e =
      termValue (entry (sel (eqb L J) (cell C I L) (cell A I L)) zero) e :=
    naturalTerms_sound proof e (by simp [Δ, hi, hl])
  change (termValue (entry (cell (replaceActionColumn A C n J) I L) zero) e : ZMod (termValue q e)) = _
  rw [transport]
  have test : termValue (eqb L J) e = if l = j then 1 else 0 := by
    simp only [eval_eqb, L, J, eval_numeral, Fin.ext_iff]
  have select : termValue (sel (eqb L J) (cell C I L) (cell A I L)) e =
      if l = j then termValue (cell C I L) e else termValue (cell A I L) e := by
    have oneVal : termValue (one : PTm k) e = 1 := eval_numeral 1 e
    by_cases same : l = j
    · simp only [sel, eval_add, eval_mul, eval_monus, test, oneVal, if_pos same,
        Nat.one_mul, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    · simp only [sel, eval_add, eval_mul, eval_monus, test, oneVal, if_neg same,
        Nat.zero_mul, Nat.sub_zero, Nat.one_mul, Nat.zero_add]
  rw [eval_entry _ _ e, select]
  by_cases same : l = j
  · subst l
    rw [if_pos rfl, Matrix.updateCol_self, Matrix.col_apply]
    change _ = (termValue (entry (cell C I J) zero) e : ZMod (termValue q e))
    rw [eval_entry _ _ e]
  · rw [if_neg same, Matrix.updateCol_ne same]
    change _ = (termValue (entry (cell A I L) zero) e : ZMod (termValue q e))
    rw [eval_entry _ _ e]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageScalarDetReading
