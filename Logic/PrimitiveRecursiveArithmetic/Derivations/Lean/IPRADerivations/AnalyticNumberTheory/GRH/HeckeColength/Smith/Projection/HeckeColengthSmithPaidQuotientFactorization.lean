import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthPrescribedMonicReading
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthMonicUnitDigits
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithBasisUnitReading
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithNormalizedDeterminantReading
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithNormalizedProjectionReading

/-! Put the finite Smith certificate in one realization of the
original prescribed monic quotient and its paid precision. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithPaidQuotientFactorization

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord subst_monicProductWord)
open HeckeColengthMonicUnitDigits (monic_raw_unit_digit_at)
open HeckeColengthMonicWordLift (prescribedMonicWord subst_prescribedMonicWord lift_monic_word_lt)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthPrescribedMonicReading (prescribed_monic_tensor_reads_powers)
open HeckeColengthRawPivotUnitReading (raw_packet_tensor_unit_fields)
open HeckeColengthResidueAlgebra (readResidueVector)
open HeckeColengthResidueDeterminant (residueMatrix)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSmithBasisPrefix (smithEmittedBasis)
open HeckeColengthSmithBasisUnitReading (read_smith_emitted_basis_determinant_unit)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit)
open HeckeColengthSmithElimination (smithState)
open HeckeColengthSmithEliminationDeterminant (smithDeterminantPaid smithStateDeterminant)
open HeckeColengthSmithExponentWord (smithExponentWord)
open HeckeColengthSmithNormalizedDeterminantReading (read_smith_paid_normalized_determinant_unit)
open HeckeColengthSmithNormalizedProjection (smithNormalizedProjection)
open HeckeColengthSmithNormalizedProjectionReading (exists_read_smith_column_permutation
  read_smith_paid_normalized_projection_factor)
open HeckeColengthSmithSourceColumns (smithEmittedColumn)
open StandardArithmetic (eval_pw eval_succ eval_zero holds_le holds_lt)
open StandardEuclideanReading (eval_eqb)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalFiniteAlgebraEmbedding (basisProductEntry subst_basisProductEntry)

open scoped BigOperators Polynomial

set_option autoImplicit false
set_option maxHeartbeats 750000

variable {k : ℕ} {Γ : List (Fm PTm k)} {K : Type*} [CommRing K]

/-- The prescribed root realizes both determinants and the
factorization of the actual finite Smith computation. -/
theorem read_paid_smith_factorization_in_prescribed_quotient (p D S A n U H W : PTm k) (ν : Fin k → ℕ)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (trueΓ : ∀ f ∈ Γ, naturalTerms.Holds f ν) :
    let cap := succ H
    let q := pw p cap
    let C := monicProductWord q D (prescribedMonicWord p cap D)
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let G := smithEmittedBasis P C p cap A n U
    let E := smithExponentWord P C p cap A n U
    let N := smithNormalizedProjection P C p cap A n U
    (Γ ⊢[PRAAx] smithCanonicalBit Q d A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    ∀ (φ : ZMod (termValue Q ν) →+* K) (a : K),
      Polynomial.eval₂ φ a (Polynomial.X^(termValue d ν) + ∑ i ∈ Finset.range (termValue d ν),
        Polynomial.monomial i (((termValue (firstMonicIrreducibleWord p d) ν /
          (termValue p ν)^i) % termValue p ν : ℕ) : ZMod (termValue Q ν))) = 0 →
      ∃ σ : Equiv.Perm (Fin (termValue n ν)), (∀ j, termValue (smithEmittedColumn P C p cap A n U (num j.val)) ν = (σ j).val) ∧
        IsUnit (residueMatrix φ G n d (fun i => a^i.val)).det ∧
        IsUnit (residueMatrix φ N n d (fun i => a^i.val)).det ∧
        ((residueMatrix φ G n d (fun i => a^i.val)) * (residueMatrix φ A n d (fun i => a^i.val))).submatrix id σ =
          Matrix.diagonal (fun i : Fin (termValue n ν) => φ (termValue (pw p (entry E (num i.val))) ν)) *
            residueMatrix φ N n d (fun i => a^i.val) := by
  intro cap q C P Q d G E N canon paid φ a root
  let basis (i : Fin (termValue d ν)) := a^i.val
  let F := prescribedMonicWord p cap D
  let T := productTable P C
  let C₁ := monicProductWord Q d (prescribedMonicWord p cap d)
  have fields := raw_packet_tensor_unit_fields (Γ := Γ) q D C S
  have hp := (prime_of_test hpc).andE₁
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw (Order.lt_succ_of_le (zero_le H)))
  have hF := lift_monic_word_lt p q D (firstMonicIrreducibleWord p D) (le_trans le_one_two hq)
  have hd := le_congr (.eqRefl one) fields.andE₂.andE₁.eqSymm hD
  have pVal : 1 < termValue p ν := by
    have num := (holds_le two p ν).1 (naturalTerms_sound hp ν trueΓ)
    simp only [two, eval_succ, eval_zero] at num
    omega
  have capVal : 0 < termValue cap ν := by simp [cap]
  have prec : termValue Q ν = (termValue p ν)^termValue cap ν := by
    have val : termValue Q ν = termValue q ν := naturalTerms_sound fields.andE₁ ν trueΓ
    simpa only [q, eval_pw] using val
  have qVal : 1 < termValue Q ν := by rw [prec]; exact Nat.one_lt_pow capVal.ne' pVal
  have qPositive : 0 < termValue Q ν := Nat.lt_trans Nat.zero_lt_one qVal
  have sameC : Γ ⊢[PRAAx] C₁ ≐ C := by
    unfold C₁ C
    ipra_congr (monicProductWord (var 0) (var 1) (prescribedMonicWord (var 2) (var 3) (var 1)) : PTm 4)
      with [fields.andE₁, fields.andE₂.andE₁, .eqRefl p, .eqRefl cap]
  have multiplication (i j : Fin (termValue d ν)) : basis i * basis j = ∑ l,
      φ (termValue (basisProductEntry T (num i.val) (num j.val) (num l.val)) ν) * basis l := by
    refine (prescribed_monic_tensor_reads_powers φ a pVal capVal prec root i j).trans ?_
    apply Finset.sum_congr rfl
    intro l _
    have digitEq : Γ ⊢[PRAAx] basisProductEntry (productTable P C₁) (num i.val) (num j.val) (num l.val) ≐
        basisProductEntry T (num i.val) (num j.val) (num l.val) := by
      unfold T
      ipra_congr (basisProductEntry (productTable (var 0) (var 1)) (var 2) (var 3) (var 4) : PTm 5)
        with [.eqRefl P, sameC, .eqRefl _, .eqRefl _, .eqRefl _]
    have read : termValue (basisProductEntry (productTable P C₁) (num i.val) (num j.val) (num l.val)) ν =
        termValue (basisProductEntry T (num i.val) (num j.val) (num l.val)) ν :=
      naturalTerms_sound digitEq ν trueΓ
    simpa only [C₁, basis] using congrArg (fun r : ℕ => φ (r : ZMod (termValue Q ν)) * basis l) read
  have dPos : 0 < termValue d ν :=
    (holds_le one d ν).1 (naturalTerms_sound hd ν trueΓ)
  have unitDigit (l : Fin (termValue d ν)) : termValue (entry (unitVector P) (num l.val)) ν =
      if l.val = 0 then 1 else 0 := by
    let Δ := lt (num l.val) d :: Γ
    have hl := (holds_lt (num l.val) d ν).2 (by simpa only [eval_numeral] using l.isLt)
    have proof := monic_raw_unit_digit_at (Γ := Δ) q D F S (num l.val) hq.wk hD.wk hF.wk Prf.hyp0
    have same : termValue (entry (unitVector P) (num l.val)) ν = termValue (eqb (num l.val) zero) ν :=
      naturalTerms_sound proof ν (fun g hg => (List.mem_cons.mp hg).elim (fun h => h ▸ hl) (trueΓ g))
    rw [same, eval_eqb, eval_numeral, eval_zero]
  have identity : readResidueVector φ (unitVector P) d basis = 1 := by
    classical
    unfold readResidueVector
    simp_rw [unitDigit]
    let i₀ : Fin (termValue d ν) := ⟨0, dPos⟩
    rw [Finset.sum_eq_single i₀]
    · simp [i₀, basis]
    · intro l _ different
      have notZero : l.val ≠ 0 := fun eq => different (Fin.ext eq)
      simp [notZero]
    · simp
  obtain ⟨σ, columns⟩ := exists_read_smith_column_permutation P C p cap A n U ν hd trueΓ
  exact ⟨σ, columns,
    read_smith_emitted_basis_determinant_unit q D F S p cap A n U hq hD hF trueΓ φ basis qPositive multiplication identity,
    read_smith_paid_normalized_determinant_unit p D S A n U H W ν hpc hD found trueΓ canon paid φ basis qPositive
      multiplication identity,
    read_smith_paid_normalized_projection_factor p D S A n U H W ν hpc hD found trueΓ canon paid φ basis σ columns qPositive
      multiplication⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithPaidQuotientFactorization
