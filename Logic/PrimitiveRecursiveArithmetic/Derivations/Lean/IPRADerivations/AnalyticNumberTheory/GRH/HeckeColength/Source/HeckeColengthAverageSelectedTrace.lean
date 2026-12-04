import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.LocalArithmetic.HeckeColengthPaidScalarQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageDualMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageOrbitGenerators
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageTraceNumerator
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueMatrixProduct

/-! Select the same rows and columns from the generated source orbit
matrix and its generated original dual Schur action. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageSelectedTrace

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup subst_table)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthAverageDualMatrix (monomialDualMatrix)
open HeckeColengthAverageMomentWeight (momentProfile subst_momentProfile)
open HeckeColengthAverageOrbitGenerators (orbitGeneratorMatrix subst_orbitGeneratorMatrix)
open HeckeColengthAverageTraceNumerator (orbitTraceNumerator orbit_trace_numerator_reads replaceActionColumn)
open HeckeColengthExponentWords (exponentCount subst_exponentCount)
open HeckeColengthPaidScalarQuotient (paidScalarQuotient paid_scalar_quotient_reads)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthResidueDeterminant (residueDeterminant subst_residueDeterminant)
open HeckeColengthResidueMatrixProduct (residueMatrixProductDims)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (subst_digitRows)
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 410000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def selectBody : PTm 3 :=
  let x := var 2
  cell (fstT x) (entry (fstT (sndT x)) (var 0)) (entry (sndT (sndT x)) (var 1))

/-- Use the same selected source row and column words on every matrix. -/
def selectOrbitMinor (A rows cols n : PTm k) : PTm k := table selectBody n n (pairT A (pairT rows cols))
ipra_subst selectOrbitMinor [subst_table, subst_pairT]

theorem select_orbit_minor_at (A rows cols n i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    Γ ⊢[PRAAx] cell (selectOrbitMinor A rows cols n) i j ≐ cell A (entry rows i) (entry cols j) := by
  refine (table_lookup selectBody n n (pairT A (pairT rows cols)) i j hi hj).eqTrans ?_
  simp only [selectBody, subst_cell, subst_entry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have both := snd_pair (Γ := Γ) A (pairT rows cols)
  exact entry_congr (entry_congr (fst_pair A (pairT rows cols)) (entry_congr both.fstE (.eqRefl i)))
    (entry_congr both.sndE (.eqRefl j))

private def packScalarBody : PTm 3 :=
  let R := fstT (var 2)
  scalarVector (modulus R) (width R) (cell (sndT (var 2)) (var 0) (var 1)) (unitVector R)

/-- Pack the actual integer orbit incidence entries in the common residue basis. -/
def packOrbitGenerators (R G rows cols : PTm k) : PTm k := table packScalarBody rows cols (pairT R G)
ipra_subst packOrbitGenerators [subst_table, subst_pairT]

theorem pack_orbit_generators_at (R G rows cols i j : PTm k)
    (hi : Γ ⊢[PRAAx] lt i rows) (hj : Γ ⊢[PRAAx] lt j cols) :
    Γ ⊢[PRAAx] cell (packOrbitGenerators R G rows cols) i j ≐
      scalarVector (modulus R) (width R) (cell G i j) (unitVector R) := by
  refine (table_lookup packScalarBody rows cols (pairT R G) i j hi hj).eqTrans ?_
  simp only [packScalarBody, subst_scalarVector, subst_cell, modulus, width, unitWord, unitVector,
    residueWordVector, subst_digitRows, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  ipra_congr (scalarVector (modulus (var 0)) (width (var 0)) (cell (var 1) (var 2) (var 3)) (unitVector (var 0)) : PTm 4)
    with [fst_pair R G, snd_pair R G, .eqRefl i, .eqRefl j]
    using [modulus, width, unitWord, unitVector, residueWordVector, subst_digitRows, subst_fstT, subst_sndT]

private def packedSourceOrbitMatrix (R K d a r t : PTm k) : PTm k :=
  let s := pw K d
  let u := s * exponentCount (momentProfile K d)
  packOrbitGenerators R (orbitGeneratorMatrix K d a r t) s u
ipra_subst packedSourceOrbitMatrix [subst_packOrbitGenerators, subst_orbitGeneratorMatrix, pw, subst_ap2,
  PTm.subst_mul, subst_exponentCount, subst_momentProfile]

/-- The numerator using the generated original orbit columns and their
actual monomial action. Both matrices use the same supplied selection. -/
def selectedAverageTraceNumerator (R T K d a r t p h f m rows cols n l : PTm k) : PTm k :=
  let s := pw K d
  let u := s * exponentCount (momentProfile K d)
  let G := packedSourceOrbitMatrix R K d a r t
  let E := monomialDualMatrix R K d r p h f m
  let action := residueMatrixProductDims R T E G s s u
  let A := selectOrbitMinor G rows cols n
  let C := selectOrbitMinor action rows cols n
  orbitTraceNumerator (modulus R) (productTable R T) (width R) (unitVector R) A C n l

/-- The generated numerator evaluates to the exact selected Cramer sum,
using the monomial action and its orbit generator in the same code. -/
theorem selected_average_trace_numerator_reads (R T K d a r t p h f m rows cols n l : PTm k)
    (e : Fin k → ℕ) (hq : 0 < termValue (modulus R) e) :
    let s := pw K d
    let u := s * exponentCount (momentProfile K d)
    let G := packedSourceOrbitMatrix R K d a r t
    let E := monomialDualMatrix R K d r p h f m
    let A := selectOrbitMinor G rows cols n
    let C := selectOrbitMinor (residueMatrixProductDims R T E G s s u) rows cols n
    termValue (selectedAverageTraceNumerator R T K d a r t p h f m rows cols n l) e =
      (∑ j : Fin (termValue n e), termValue (entry
        (residueDeterminant (modulus R) (productTable R T) (width R) (unitVector R)
          (replaceActionColumn A C n (num j.val)) n) l) e) % termValue (modulus R) e := by
  intro s u G E A C
  exact orbit_trace_numerator_reads (modulus R) (productTable R T) (width R) (unitVector R) A C n l e hq

/-- The determinant denominator at the scalar coordinate of the same
selected generator minor that is used by the numerator. -/
def selectedAverageTraceDenominator (R T K d a r t rows cols n : PTm k) : PTm k :=
  let A := selectOrbitMinor (packedSourceOrbitMatrix R K d a r t) rows cols n
  entry (residueDeterminant (modulus R) (productTable R T) (width R) (unitVector R) A n) zero
ipra_subst selectedAverageTraceDenominator [subst_entry, subst_residueDeterminant, subst_selectOrbitMinor,
  subst_packedSourceOrbitMatrix, subst_productTable, modulus, width, unitVector, residueWordVector,
  subst_digitRows, unitWord, subst_fstT, subst_sndT, ConciseIPRA.PTm.subst_zero]

/-- Extract one trace coordinate at destination precision `c` from the
higher-precision generated numerator and its own denominator. -/
def selectedAverageTraceQuotient (R T K d a r t p h f m rows cols n l c : PTm k) : PTm k :=
  let Y := selectedAverageTraceNumerator R T K d a r t p h f m rows cols n l
  let D := selectedAverageTraceDenominator R T K d a r t rows cols n
  paidScalarQuotient p c D Y

/-- Literal trace coordinate recovery once the generated numerator has
paid the denominator at the working precision. -/
theorem selected_average_trace_quotient_reads (R T K d a r t p h f m rows cols n l c X : PTm k)
    (hp : Γ ⊢[PRAAx] prime p) :
    let Y := selectedAverageTraceNumerator R T K d a r t p h f m rows cols n l
    let D := selectedAverageTraceDenominator R T K d a r t rows cols n
    let q := pw p (val p D) * pw p c
    (Γ ⊢[PRAAx] D ≐ succ (pred D)) →
    (Γ ⊢[PRAAx] rem (D*X) q ≐ rem Y q) →
    (Γ ⊢[PRAAx] selectedAverageTraceQuotient R T K d a r t p h f m rows cols n l c ≐ rem X (pw p c)) := by
  intro Y D q hd pay
  exact paid_scalar_quotient_reads p c D Y X hp hd pay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageSelectedTrace
