import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageOrbitWords
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Source.HeckeColengthAverageMomentWeight
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthPivotMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueSums

/-! The original dual Schur operator on one monomial, using the
computed orbit incidence and exact one-copy moment weight. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageDualMatrix

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup subst_table)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthAverageOrbitWords (orbitWordIncidence subst_orbitWordIncidence)
open HeckeColengthAverageMomentWeight (momentProfile momentWeight)
open HeckeColengthExponentWords (exponentWords)
open HeckeColengthPackedMinor (modulus width unitWord)
open HeckeColengthPivotMatrix (unitVector)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthSelectedDeterminant (residueWordVector)
open TerminalRowMultiplicity (subst_digitRows)

set_option autoImplicit false
set_option maxHeartbeats 440000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def dualCell (R K d r M η i j : PTm k) : PTm k :=
  scalarVector (modulus R) (width R) (η * orbitWordIncidence K d r i j M) (unitVector R)
ipra_subst dualCell [subst_scalarVector, subst_orbitWordIncidence, PTm.subst_mul, unitVector, residueWordVector,
  subst_digitRows, modulus, width, unitWord, subst_fstT, subst_sndT]

private def dualData (R K d r M η : PTm k) : PTm k := pairVector 5 ![R,K,d,r,M,η]
ipra_subst dualData [pairVector, subst_pairT]

private def dualBody : PTm 3 :=
  let x := var 2
  dualCell (pairVectorField 5 x 0) (pairVectorField 5 x 1) (pairVectorField 5 x 2)
    (pairVectorField 5 x 3) (pairVectorField 5 x 4) (pairVectorField 5 x 5) (var 0) (var 1)

/-- The actual weighted matrix for one retained monomial of the original
single-copy moment computation. -/
def monomialDualMatrix (R K d r p h f m : PTm k) : PTm k :=
  let M := entry (exponentWords (momentProfile K d)) m
  let η := momentWeight K d m p h f
  table dualBody (pw K d) (pw K d) (dualData R K d r M η)

/-- Read the exact local coefficient of the original monomial operator at
any tensor pair and any coordinate of the common local residue basis. -/
theorem monomial_dual_matrix_at (R K d r p h f m i j l : PTm k)
    (hi : Γ ⊢[PRAAx] lt i (pw K d)) (hj : Γ ⊢[PRAAx] lt j (pw K d))
    (hl : Γ ⊢[PRAAx] lt l (width R)) :
    let M := entry (exponentWords (momentProfile K d)) m
    let η := momentWeight K d m p h f
    Γ ⊢[PRAAx] entry (cell (monomialDualMatrix R K d r p h f m) i j) l ≐
      rem ((η * orbitWordIncidence K d r i j M) * entry (unitVector R) l) (modulus R) := by
  intro M η
  have atCell : Γ ⊢[PRAAx] cell (monomialDualMatrix R K d r p h f m) i j ≐ dualCell R K d r M η i j := by
    refine (table_lookup dualBody (pw K d) (pw K d) (dualData R K d r M η) i j hi hj).eqTrans ?_
    simp only [dualBody, subst_dualCell, subst_pairVectorField, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    have read (a : Fin 6) : Γ ⊢[PRAAx] pairVectorField 5 (dualData R K d r M η) a ≐ ![R,K,d,r,M,η] a :=
      pairVectorField_eq 5 ![R,K,d,r,M,η] (.eqRefl _) a
    ipra_congr (dualCell (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
      with [read 0, read 1, read 2, read 3, read 4, read 5, .eqRefl i, .eqRefl j]
  exact (entry_congr atCell (.eqRefl l)).eqTrans
    (scalar_vector_at (modulus R) (width R) (η * orbitWordIncidence K d r i j M) (unitVector R) l hl)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthAverageDualMatrix
