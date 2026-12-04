import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithPaymentReading
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.StandardBoundedNumerals

/-! A payment equality in the same actual quotient basis gives the
literal closed iPRA payment proof because both packed outputs are reduced. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithPaymentNumerals

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open StandardArithmetic (holds_lt eval_shift eval_rem eval_var)
open StandardGaussianFiniteFolds (eval_numeral)
open RuntimeDeterminantPermutationReading (eval_entry)
open StandardBoundedNumerals (prove_bounded_at_numerals)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPackedSmithInput (packedSmithInput)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthRawResidueInput (rawInputVector)
open HeckeColengthRawWordEdge (readRawRow)
open HeckeColengthResidueDeterminant (residueDeterminant)
open HeckeColengthSmithPaymentReading (packed_smith_payment_reads)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)
open HeckeColengthResidueAlgebra (productVector product_vector_at packed_vectors_eq_of_entries readResidueVector)
open HeckeColengthResidueSums (scalarVector scalar_vector_at)
open TerminalJetResidueProducts (productCoordinate)

set_option autoImplicit false
set_option maxHeartbeats 780000

private abbrev closedAssignment : Fin 0 → ℕ := Fin.elim0

/-- Equality in the actual free quotient basis fixes the canonical
coordinates of the literal payment product and target vector. Each
coordinate equality gives a closed proof at the supplied packet. -/
theorem prove_packed_payment_at_numerals (Q T d A B b U : PTm 0)
    (positive : 0 < termValue Q closedAssignment)
    {K : Type*} [CommRing K] [Algebra (ZMod (termValue Q closedAssignment)) K]
    (basis : Module.Basis (Fin (termValue d closedAssignment)) (ZMod (termValue Q closedAssignment)) K)
    (paid : readResidueVector (algebraMap (ZMod (termValue Q closedAssignment)) K) (productVector Q T d A B) d basis =
      readResidueVector (algebraMap (ZMod (termValue Q closedAssignment)) K) (scalarVector Q d b U) d basis) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] productVector Q T d A B ≐ scalarVector Q d b U := by
  let X := productVector Q T d A B
  let Y := scalarVector Q d b U
  let Z := ZMod (termValue Q closedAssignment)
  let xd (i : Fin (termValue d closedAssignment)) : Z := termValue (entry X (num i.val)) closedAssignment
  let yd (i : Fin (termValue d closedAssignment)) : Z := termValue (entry Y (num i.val)) closedAssignment
  have linear : (∑ j, xd j • basis j) = ∑ j, yd j • basis j := by
    simpa only [xd, yd, X, Y, Z, readResidueVector, Algebra.smul_def] using paid
  have digitEq : xd = yd := by
    have same := congrArg (fun x : K => ⇑(basis.repr x)) linear
    rw [Module.Basis.repr_sum_self, Module.Basis.repr_sum_self] at same
    exact same
  have natEq (i : Fin (termValue d closedAssignment)) :
      termValue (entry X (num i.val)) closedAssignment = termValue (entry Y (num i.val)) closedAssignment := by
    let j : PTm 0 := num i.val
    let Δ : List (Fm PTm 0) := [lt j d]
    have live := (holds_lt j d closedAssignment).2 (by simpa only [j, eval_numeral] using i.isLt)
    have lhs := naturalTerms_sound (product_vector_at (Γ := Δ) Q T d A B j Prf.hyp0) closedAssignment (by simp [Δ, live])
    have rhs := naturalTerms_sound (scalar_vector_at (Γ := Δ) Q d b U j Prf.hyp0) closedAssignment (by simp [Δ, live])
    change termValue (entry X j) closedAssignment = termValue (productCoordinate Q T d A B j) closedAssignment at lhs
    change termValue (entry Y j) closedAssignment = termValue (rem (b*entry U j) Q) closedAssignment at rhs
    have xBound : termValue (entry X j) closedAssignment < termValue Q closedAssignment := by
      rw [lhs, productCoordinate, eval_rem _ _ _ positive]
      exact Nat.mod_lt _ positive
    have yBound : termValue (entry Y j) closedAssignment < termValue Q closedAssignment := by
      rw [rhs, eval_rem _ _ _ positive]
      exact Nat.mod_lt _ positive
    have neq : NeZero (termValue Q closedAssignment) := ⟨Nat.ne_of_gt positive⟩
    have eq := congrArg ZMod.val (congrFun digitEq i)
    simpa only [xd, yd, Z, ZMod.val_natCast, Nat.mod_eq_of_lt xBound, Nat.mod_eq_of_lt yBound, j] using eq
  let test : BFm 0 := .all d (.eq (entry (Syn.shift X) (var 0)) (entry (Syn.shift Y) (var 0)))
  have truth : naturalTerms.Holds (formula test) closedAssignment := by
    change ∀ j : ℕ, naturalTerms.Holds (lt (var 0) (Syn.shift d)) (Fin.cases j closedAssignment) →
      termValue (entry (Syn.shift X) (var 0)) (Fin.cases j closedAssignment) =
        termValue (entry (Syn.shift Y) (var 0)) (Fin.cases j closedAssignment)
    intro j live
    have hj := (holds_lt (var 0) (Syn.shift d) (Fin.cases j closedAssignment)).1 live
    have ltJ : j < termValue d closedAssignment := by
      simpa only [eval_shift, eval_var, Fin.cases_zero] using hj
    simpa only [eval_entry, eval_shift, eval_numeral, eval_var, Fin.cases_zero] using natEq ⟨j, ltJ⟩
  have testProof := prove_bounded_at_numerals test closedAssignment truth
  have noVariables : (fun i : Fin 0 => num (closedAssignment i)) = var := by funext i; exact Fin.elim0 i
  rw [noVariables, Fm.subst_id] at testProof
  exact packed_vectors_eq_of_entries d X Y ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ testProof

/-- The original marked quotient payment supplies a closed proof of
payment for the actual word-compiled source matrix and multiplier. -/
theorem prove_marked_source_payment_at_numerals (P C A W n b : PTm 0)
    (positive : 0 < termValue (modulus P) closedAssignment)
    {K : Type*} [CommRing K] [Algebra (ZMod (termValue (modulus P) closedAssignment)) K]
    (basis : Module.Basis (Fin (termValue (width P) closedAssignment)) (ZMod (termValue (modulus P) closedAssignment)) K)
    (source : Matrix (Fin (termValue n closedAssignment)) (Fin (termValue n closedAssignment)) K)
    (multiplier : K) :
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let U := unitVector P
    let φ := algebraMap (ZMod (termValue Q closedAssignment)) K
    (∀ i j, basis i * basis j = ∑ l : Fin (termValue d closedAssignment),
      φ (termValue (basisProductEntry T (num i.val) (num j.val) (num l.val)) closedAssignment) * basis l) →
    readResidueVector φ U d basis = 1 →
    (∀ i j, readRawRow φ A (num j.val + n*num i.val) basis = source i j) →
    readRawRow φ W zero basis = multiplier →
    source.det * multiplier = φ (termValue b closedAssignment) →
    (([] : List (Fm PTm 0)) ⊢[PRAAx]
      productVector Q T d (residueDeterminant Q T d U (packedSmithInput P A n n) n) (rawInputVector P W zero) ≐
        scalarVector Q d b U) := by
  intro Q d T U φ table unit entries payment paid
  exact prove_packed_payment_at_numerals Q T d _ _ b U positive basis
    ((packed_smith_payment_reads φ C A W n b positive basis table unit source multiplier entries payment).2 paid)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithPaymentNumerals
