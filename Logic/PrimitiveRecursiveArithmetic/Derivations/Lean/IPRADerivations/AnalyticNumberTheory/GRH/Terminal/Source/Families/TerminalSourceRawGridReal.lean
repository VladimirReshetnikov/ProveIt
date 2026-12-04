import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceRawGridGram
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantConjugation

/-!
# The actual integer-node filling grid is real

The selected Gaussian rational matrices have entries that are powers of the
real grid node. Conjugation fixes their scalar determinants and the full
product, providing an exact object readback at every live cell.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRawGridReal

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point subst_point point_congr native_real point_power)
open GaussianRationalConjugationFiniteOperations (point_product point_body_at)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint nativePoint)
open GaussianRationalFiniteProduct (product_congr_bounded)
open GaussianRationalHorner (canonical_unique represents_congr)
open GaussianRationalReciprocal (power subst_power)
open GaussianScalarDeterminant (scalarDet)
open GaussianScalarDeterminantConjugation (conjugateCells determinant_conjugate)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalBorderingColumns (columnCount)
open TerminalDiagramRadix (diagramRadix)
open TerminalFillingDiagramRows (diagramPolynomials)
open TerminalFillingPaddedCoefficients (fillingGrid filling_grid_at)
open TerminalFillingPolynomialMinor (scalarTable subst_scalarTable scalar_at exponentAt)
open TerminalFillingPolynomialProduct (fillingValue scalarBody scalar_column_at)
open TerminalSourceFamilyTable (familyAt profile)
open TerminalSourceRawCoefficientTrace (rawCoefficientHorizon)
open TerminalSourceRawFibreMarking (rawFibreMarking)
open TerminalSourceRawGridGram (rawSourceGrid)

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact integer evaluation node is fixed by Gaussian conjugation. -/
theorem grid_point_real (j : PTm n) : Γ ⊢[PRAAx] point (gridPoint j) ≐ gridPoint j := by
  let q := gridPoint j
  let g := nativePoint j
  have h := GaussianRationalFiniteGridIdentity.point_represents (Γ := Γ) j
  have fixed := native_real (Γ := Γ) (ZT.ofNat j)
  exact canonical_unique _ _ _ _ (GaussianRationalConjugation.point_canonical q)
    (GaussianRationalFiniteGridIdentity.point_canonical j) (le_refl _)
    (represents_congr (.eqRefl _) fixed (.eqRefl _) (GaussianRationalConjugation.point_represents q g one (le_refl _) h)) h

private theorem det_real (E b h z : PTm n) (real : Γ ⊢[PRAAx] point z ≐ z) :
    Γ ⊢[PRAAx] point (scalarDet (scalarTable E b h z) h) ≐ scalarDet (scalarTable E b h z) h := by
  apply determinant_conjugate
  unfold conjugateCells
  refine .allI (.impI (.allI (.impI ?_)))
  let sh (t : PTm n) := Syn.shift (Syn.shift t)
  let i : PTm (n+1+1) := var (Fin.succ 0)
  let j : PTm (n+1+1) := var 0
  let Δ := lt j (sh h) :: (lt (var 0) (Syn.shift h) :: Γ.map Fm.shift).map Fm.shift
  have hi : Δ ⊢[PRAAx] lt i (sh h) :=
    (Order.shift_lt (Prf.hyp0 : (lt (var 0) (Syn.shift h) :: Γ.map Fm.shift) ⊢[PRAAx]
      lt (var 0) (Syn.shift h))).wk
  have hj : Δ ⊢[PRAAx] lt j (sh h) := Prf.hyp0
  have fixed : Δ ⊢[PRAAx] point (sh z) ≐ sh z := by
    simpa only [Δ, sh, Fm.shift, Fm.subst_eq, Syn.shift, subst_point] using real.shift.wk.shift.wk
  have p : Δ ⊢[PRAAx] point (power (sh z) (exponentAt (sh E) (sh b) i j)) ≐
      power (sh z) (exponentAt (sh E) (sh b) i j) := by
    refine (point_power _ _).eqTrans ?_
    ipra_congr (power (var 0) (var 1) : PTm 2)
      with [fixed, .eqRefl (exponentAt (sh E) (sh b) i j)]
  have atCell := scalar_at (sh E) (sh b) (sh h) (sh z) i j hi hj
  have out := (point_congr atCell).eqTrans (p.eqTrans atCell.eqSymm)
  simpa only [Δ, sh, i, j, Syn.shift, subst_point, subst_cell, subst_scalarTable, Syn.subst_var] using out.eqSymm

/-- Every product of the given literal filling minors at a real node is real. -/
theorem filling_value_real (F b d z : PTm n) (real : Γ ⊢[PRAAx] point z ≐ z) :
    Γ ⊢[PRAAx] point (fillingValue F b d z) ≐ fillingValue F b d z := by
  unfold fillingValue
  refine (point_product scalarBody d (pairT F (pairT b z))).eqTrans
    (product_congr_bounded _ _ _ _ _ (.allI (.impI ?_)))
  let Δ := lt (var 0) (Syn.shift d) :: Γ.map Fm.shift
  have fixed : Δ ⊢[PRAAx] point (Syn.shift z) ≐ Syn.shift z := by
    simpa only [Δ, Fm.shift, Fm.subst_eq, Syn.shift, subst_point] using real.shift.wk
  let C := entry (Syn.shift F) (var 0)
  have core := det_real (fstT C) (Syn.shift b) (sndT C) (Syn.shift z) fixed
  have atFactor := scalar_column_at (Γ := Δ) (Syn.shift F) (Syn.shift b) (var 0) (Syn.shift z)
  have out := (point_congr atFactor).eqTrans (core.eqTrans atFactor.eqSymm)
  simpa only [Δ, Syn.shift, subst_pairT, point_body_at] using out

/-- All live entries of the literal raw source grid are fixed by conjugation. -/
theorem raw_grid_cell_real (D U S r c i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (length (familyAt S (succ r) c)))
    (hj : Γ ⊢[PRAAx] lt j (succ (rawCoefficientHorizon D U S r c))) :
    Γ ⊢[PRAAx] point (cell (rawSourceGrid D U S r c) i j) ≐ cell (rawSourceGrid D U S r c) i j := by
  let d := columnCount (profile S r c)
  let F := familyAt S (succ r) c
  let G := diagramPolynomials D (rawFibreMarking D U F d) d (length F)
  let b := diagramRadix D d
  let H := rawCoefficientHorizon D U S r c
  have read := filling_grid_at G b d (length F) H i j hi hj
  exact (point_congr read).eqTrans ((filling_value_real (entry G i) b d (gridPoint j)
    (grid_point_real j)).eqTrans read.eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRawGridReal
