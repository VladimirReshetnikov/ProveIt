import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithPaidExponentReading
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Projection.HeckeColengthSmithBasisPrefix
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthRectangularCertificateReading
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithClearing

/-! Carry the original coordinate basis using the transpose of the
actual emitted Smith matrix and the same bounded exponent word. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithCoordinateCarrier

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthColumnPrefixDeterminant (columnExponentSum)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthRectangularCertificateReading (read_rectangular_coefficient_certificate)
open HeckeColengthRectangularPrefix (rectangularCoefficientPrefix)
open HeckeColengthRectangularQuotientReading (readRectangularResidueMatrix)
open HeckeColengthResidueAlgebra (readResidueVector read_residue_vector_of_value_eq)
open HeckeColengthResidueDeterminant (residueMatrix)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSmithBasisPrefix (smithEmittedBasis)
open HeckeColengthSmithCanonicalBit (smithCanonicalBit)
open HeckeColengthSmithClearing (smithTranspose smith_transpose_at)
open HeckeColengthSmithElimination (smithState)
open HeckeColengthSmithEliminationDeterminant (smithDeterminantPaid smithStateDeterminant)
open HeckeColengthSmithExponentWord (smithExponentWord)
open HeckeColengthSmithPaidExponentReading (read_paid_smith_exponent_budget)
open StandardArithmetic (holds_le holds_lt eval_sumF eval_inst2)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalFiniteAlgebraEmbedding (basisProductEntry)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 630000

variable {k : ℕ} {Γ : List (Fm PTm k)} {K : Type*} [CommRing K]

private theorem read_smith_transpose (P A n : PTm k) (ν : Fin k → ℕ)
    (φ : ZMod (termValue (modulus P) ν) →+* K) (basis : Fin (termValue (width P) ν) → K) :
    readRectangularResidueMatrix φ (smithTranspose A n) n n (width P) basis =
      (residueMatrix φ A n (width P) basis).transpose := by
  ext i j
  let I : PTm k := num i.val
  let J : PTm k := num j.val
  have row := (holds_lt I n ν).2 (by simpa only [I, eval_numeral] using i.isLt)
  have col := (holds_lt J n ν).2 (by simpa only [J, eval_numeral] using j.isLt)
  let Δ := [lt J n, lt I n]
  have eq : termValue (cell (smithTranspose A n) I J) ν = termValue (cell A J I) ν :=
    naturalTerms_sound (smith_transpose_at (Γ := Δ) A n I J Prf.hyp0.wk Prf.hyp0) ν (by simp [Δ, row, col])
  exact read_residue_vector_of_value_eq φ (width P) basis eq

private theorem read_column_exponent_total (E n : PTm k) (ν : Fin k → ℕ) :
    termValue (columnExponentSum E n) ν = ∑ j : Fin (termValue n ν), termValue (entry E (num j.val)) ν := by
  let f : PTm 2 := entry (var 1) (var 0)
  change termValue (ap2 (sumF f) n E) ν = _
  rw [eval_sumF, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← eval_numeral j.val ν, ← eval_inst2]
  simp only [f, inst2, subst_entry, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The actual computed quotient carrier acts on the transpose of the
actual emitted basis. Its determinant and row-divisibility use the
same precision and original computed exponents. -/
theorem read_paid_smith_coordinate_carrier (p D S A n H W : PTm k) (ν : Fin k → ℕ)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (hn : Γ ⊢[PRAAx] le one n) (trueΓ : ∀ f ∈ Γ, naturalTerms.Holds f ν) :
    let cap := succ H
    let q := pw p cap
    let C := monicProductWord q D (prescribedMonicWord p cap D)
    let P := rawPacketFromTensor q D C S
    let Q := modulus P
    let d := width P
    let T := productTable P C
    let U := unitVector P
    let G := smithEmittedBasis P C p cap A n U
    let E := smithExponentWord P C p cap A n U
    let Y := smithTranspose G n
    let B := rectangularCoefficientPrefix P C Y p E n n n
    (Γ ⊢[PRAAx] smithCanonicalBit Q d A n ≐ one) →
    (Γ ⊢[PRAAx] smithDeterminantPaid P C p H (smithStateDeterminant P C U (smithState A n zero U)) W) →
    ∀ (φ : ZMod (termValue Q ν) →+* K) (basis : Fin (termValue d ν) → K),
      0 < termValue Q ν →
      (∀ i j, basis i * basis j = ∑ l, φ (termValue (basisProductEntry T (num i.val) (num j.val) (num l.val)) ν) * basis l) →
      readResidueVector φ U d basis = 1 →
      let V := residueMatrix φ B n d basis
      V.det ∣ (termValue p ν : K)^termValue H ν ∧
        ∀ i j, (termValue p ν : K)^termValue (entry E (num j.val)) ν ∣
          (V * (residueMatrix φ G n d basis).transpose) i j := by
  intro cap q C P Q d T U G E Y B canon paid φ basis positive multiplication unit V
  let pay := le (columnExponentSum E n) H
  let Δ := pay :: Γ
  have exponentBudget := read_paid_smith_exponent_budget p D S A n H W ν hpc hD found trueΓ canon paid
  have hpay : naturalTerms.Holds pay ν := (holds_le _ _ ν).2 (by
    rw [read_column_exponent_total]
    exact exponentBudget)
  have hΔ (f : Fm PTm k) (hf : f ∈ Δ) : naturalTerms.Holds f ν :=
    (List.mem_cons.mp hf).elim (fun h => h ▸ hpay) (trueΓ f)
  have carries := read_rectangular_coefficient_certificate p D S Y E n n H hpc.wk hD.wk found.wk hn.wk
    Prf.hyp0 hΔ φ basis positive multiplication unit
  have projection : readRectangularResidueMatrix φ Y n n d basis = (residueMatrix φ G n d basis).transpose :=
    read_smith_transpose P G n ν φ basis
  exact ⟨carries.2.1, projection ▸ carries.2.2⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthSmithCoordinateCarrier
