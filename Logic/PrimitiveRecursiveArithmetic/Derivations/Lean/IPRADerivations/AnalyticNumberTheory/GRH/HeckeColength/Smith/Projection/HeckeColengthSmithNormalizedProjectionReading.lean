import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithNormalizedProjection
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthRectangularQuotientReading
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithTriangularProjection

/-! The exact factorization of the source projection reads in the same
residue algebra as its determinant and inverse certificate. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithNormalizedProjectionReading

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthRectangularQuotientReading (read_rectangular_residue_product)
open HeckeColengthResidueAlgebra (readResidueVector read_residue_vector_of_value_eq)
open HeckeColengthResidueDeterminant (residueMatrix)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSmithBasisPrefix (smithEmittedBasis)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit)
open HeckeColengthSmithElimination (smithState)
open HeckeColengthSmithEliminationDeterminant (smithDeterminantPaid smithStateDeterminant)
open HeckeColengthSmithExponentWord (smithExponentWord)
open HeckeColengthSmithNormalizedProjection (smithNormalizedProjection monic_smith_paid_normalized_projection_factor_at)
open HeckeColengthSmithSourceColumns (smithEmittedColumn)
open HeckeColengthSmithTriangularProjection (smith_emitted_column_original_bound)
open HeckeColengthSmithColumnHistory (smith_emitted_columns_distinct)
open RuntimeDeterminantPermutationReading (eval_entry)
open StandardArithmetic (eval_mul holds_lt)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 640000

variable {k : ℕ} {Γ : List (Fm PTm k)} {K : Type*} [CommRing K]

/-- The actual natural-valued emitted addresses form a permutation of
the source columns. Its apply function is the bounded program. -/
theorem exists_read_smith_column_permutation (P C p H A n U : PTm k) (ν : Fin k → ℕ)
    (hD : Γ ⊢[PRAAx] le one (width P)) (trueΓ : ∀ f ∈ Γ, naturalTerms.Holds f ν) :
    ∃ σ : Equiv.Perm (Fin (termValue n ν)), ∀ j,
      termValue (smithEmittedColumn P C p H A n U (num j.val)) ν = (σ j).val := by
  let f (i : Fin (termValue n ν)) := smithEmittedColumn P C p H A n U (num i.val)
  have live (i : Fin (termValue n ν)) :
      naturalTerms.Holds (lt (num i.val) n) ν :=
    (holds_lt _ _ ν).2 (by simpa only [eval_numeral] using i.isLt)
  have bound (i : Fin (termValue n ν)) : termValue (f i) ν < termValue n ν := by
    have proof := smith_emitted_column_original_bound P C p H A n U (num i.val) hD.wk Prf.hyp0
    exact (holds_lt _ _ ν).1 (naturalTerms_sound proof ν (fun g hg =>
      (List.mem_cons.mp hg).elim (fun h => h ▸ live i) (trueΓ g)))
  let m (i : Fin (termValue n ν)) : Fin (termValue n ν) := ⟨termValue (f i) ν, bound i⟩
  have ordered (i j : Fin (termValue n ν)) (less : i < j) : m i ≠ m j := by
    intro eq
    have proof := smith_emitted_columns_distinct P C p H A n U (num i.val) (num j.val)
      hD.wk.wk Prf.hyp0 Prf.hyp0.wk
    have ltij := (holds_lt (num i.val) (num j.val) ν).2 (by simpa only [eval_numeral] using Fin.lt_def.mp less)
    have hctx (g : Fm PTm k) (hg : g ∈ lt (num i.val) (num j.val) :: lt (num j.val) n :: Γ) :
        naturalTerms.Holds g ν := by
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ltij
      rcases List.mem_cons.mp hg with rfl | hg
      · exact live j
      · exact trueΓ g hg
    exact (naturalTerms_sound proof ν hctx) (congrArg Fin.val eq)
  have injective : Function.Injective m := by
    intro i j same
    rcases lt_trichotomy i j with h | h | h
    · exact (ordered i j h same).elim
    · exact h
    · exact (ordered j i h same.symm).elim
  exact ⟨Equiv.ofBijective m ⟨injective, Finite.surjective_of_injective injective⟩, fun j => rfl⟩

/-- The emitted left projection of the actual original selected matrix,
in the literal pivot-column order, equals its prime-power diagonal
times the actual normalized matrix in the interpreted residue ring. -/
theorem read_smith_paid_normalized_projection_factor (p D S A n U H W : PTm k) (ν : Fin k → ℕ)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (trueΓ : ∀ f ∈ Γ, naturalTerms.Holds f ν) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let G := smithEmittedBasis P C p (succ H) A n U
    let E := smithExponentWord P C p (succ H) A n U
    let N := smithNormalizedProjection P C p (succ H) A n U
    (Γ ⊢[PRAAx] smithCanonicalBit Q d A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    ∀ (φ : ZMod (termValue Q ν) →+* K) (basis : Fin (termValue d ν) → K)
      (σ : Equiv.Perm (Fin (termValue n ν))),
      (∀ j, termValue (smithEmittedColumn P C p (succ H) A n U (num j.val)) ν = (σ j).val) →
      0 < termValue Q ν →
      (∀ i j, basis i * basis j = ∑ l, φ (termValue (basisProductEntry T (num i.val) (num j.val) (num l.val)) ν) * basis l) →
      ((residueMatrix φ G n d basis) * (residueMatrix φ A n d basis)).submatrix id σ =
        Matrix.diagonal (fun i : Fin (termValue n ν) => φ (termValue (pw p (entry E (num i.val))) ν)) *
          residueMatrix φ N n d basis := by
  intro q C P Q d T G E N canon paid φ basis σ columns positive multiplication
  let B := residueMatrixProductRect P C G A n n
  have product : residueMatrix φ B n d basis = residueMatrix φ G n d basis * residueMatrix φ A n d basis :=
    read_rectangular_residue_product φ C G A n n positive basis multiplication
  rw [← product]
  ext i j
  let I : PTm k := num i.val
  let J : PTm k := num j.val
  let J₀ := smithEmittedColumn P C p (succ H) A n U J
  let b := pw p (entry E I)
  let V := cell B I J₀
  let w := cell N I J
  have row := (holds_lt I n ν).2 (by simpa only [I, eval_numeral] using i.isLt)
  have col := (holds_lt J n ν).2 (by simpa only [J, eval_numeral] using j.isLt)
  have coeff (l : Fin (termValue d ν)) :
      termValue (entry V (num l.val)) ν = termValue b ν * termValue (entry w (num l.val)) ν := by
    let Δ := lt (num l.val) d :: lt J n :: lt I n :: Γ
    have step := monic_smith_paid_normalized_projection_factor_at p D S A n U H W I J (num l.val)
      hpc.wk.wk.wk hD.wk.wk.wk found.wk.wk.wk Prf.hyp0.wk.wk Prf.hyp0.wk canon.wk.wk.wk paid.wk.wk.wk Prf.hyp0
    have digit := (holds_lt (num l.val) d ν).2 (by simpa only [eval_numeral] using l.isLt)
    have hΔ (f : Fm PTm k) (hf : f ∈ Δ) : naturalTerms.Holds f ν := by
      rcases List.mem_cons.mp hf with rfl | hf
      · exact digit
      rcases List.mem_cons.mp hf with rfl | hf
      · exact col
      rcases List.mem_cons.mp hf with rfl | hf
      · exact row
      · exact trueΓ f hf
    have read : termValue (entry V (num l.val)) ν = termValue (b * entry w (num l.val)) ν :=
      naturalTerms_sound step ν hΔ
    rwa [eval_mul] at read
  rw [Matrix.diagonal_mul]
  change readResidueVector φ (cell B I (num (σ j).val)) d basis = φ (termValue b ν) * readResidueVector φ w d basis
  have addr : termValue (cell B I (num (σ j).val)) ν = termValue V ν := by
    simp only [V, J₀, J, cell, eval_entry, eval_numeral, columns j]
  rw [read_residue_vector_of_value_eq φ d basis addr]
  unfold readResidueVector
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [coeff l, Nat.cast_mul, map_mul, _root_.mul_assoc]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithNormalizedProjectionReading
