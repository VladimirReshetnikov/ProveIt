import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthRectangularDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthRectangularRestriction

/-! One computed rectangular carrier supplies the determinant and all original Smith restrictions. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRectangularCertificate

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann
open PacketLanguage (primeCode)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthColumnDivisibility (divisible_source_column_cell_at)
open HeckeColengthColumnPrefixDeterminant (columnExponentSum column_exponent_le_sum determinantDigit)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicWordLift (prescribedMonicWord)
open HeckeColengthNormalizedColumn (divisible_residue_row_at)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthRectangularDeterminant (monic_rectangular_prefix_det_at)
open HeckeColengthRectangularPrefix (rectangularCoefficientPrefix)
open HeckeColengthRectangularRestriction (monic_rectangular_prefix_restriction)
open HeckeColengthResidueMatrixProduct (residueMatrixProductRect)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)

set_option autoImplicit false
set_option maxHeartbeats 500000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- The same computed coefficient matrix realizes the scalar
determinant and every prescribed restriction on the original
projected family at precision one beyond the supplied cost. -/
theorem monic_rectangular_coefficient_certificate_at (p D S A E n r H i j l : PTm k)
    (hpc : Γ ⊢[PRAAx] le one (ap1 primeCode p)) (hD : Γ ⊢[PRAAx] le one D)
    (found : Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p D) (pw p D))
    (budget : Γ ⊢[PRAAx] le (columnExponentSum E r) H)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j r) :
    let q := pw p (succ H)
    let C := monicProductWord q D (prescribedMonicWord p (succ H) D)
    let P := rawPacketFromTensor q D C S
    let K := rectangularCoefficientPrefix P C A p E n r r
    let Y := residueMatrixProductRect P C K A n r
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] determinantDigit P C K n l ≐
      rem (pw p (columnExponentSum E r) * entry (unitVector P) l) (modulus P) ⋏
      rem (entry (cell Y i j) l) (pw p (entry E j)) ≐ zero) := by
  intro q C P K Y hl
  let b := pw p (entry E j)
  have hn : Γ ⊢[PRAAx] le one n := le_trans (Order.succ_le_succ (zero_le i)) hi
  have he := le_trans (column_exponent_le_sum E j r hj) (le_trans budget (le_succ_self H))
  have det := monic_rectangular_prefix_det_at p D S A E n r H r l hpc hD found hn (le_refl r) hl
  have col := monic_rectangular_prefix_restriction p D S A E n r H j r hpc hD found he hj (le_refl r)
  have row := divisible_source_column_cell_at (modulus P) (width P) b Y n j i hi col
  exact .andI det (divisible_residue_row_at (modulus P) (width P) b (cell Y i j) l row hl).andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthRectangularCertificate
