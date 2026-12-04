import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCarryCoefficientAction

/-! Pack the ordinary matrix product in the same residue tensor basis. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueMatrixProduct

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table table_lookup subst_table)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthCarryCoefficientAction (monic_scaled_carry_matrix_action_at)
open HeckeColengthCarryCoefficientSum (carryDotSum subst_carryDotSum)
open HeckeColengthCarryScale (scaledCarryTable)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPivotMatrix (sourceColumn)
open HeckeColengthPivotSelection (carryColumn choosePivot)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)

set_option autoImplicit false
set_option maxHeartbeats 550000

variable {k : ℕ} {Γ : List (Fm PTm k)}

private def matrixData (P C M A n : PTm k) : PTm k := pairVector 4 ![P,C,M,A,n]
ipra_subst matrixData [pairVector, subst_pairT]

private def field (x : PTm k) (i : Fin 5) : PTm k := pairVectorField 4 x i

private theorem subst_field {n : ℕ} (σ : Fin k → PTm n) (x : PTm k) (i : Fin 5) :
    Syn.subst σ (field x i) = field (Syn.subst σ x) i := subst_pairVectorField σ 4 x i

private theorem field_at (P C M A n : PTm k) (i : Fin 5) :
    Γ ⊢[PRAAx] field (matrixData P C M A n) i ≐ ![P,C,M,A,n] i :=
  pairVectorField_eq 4 ![P,C,M,A,n] (.eqRefl _) i

private def dotCoordinate (P C M A n i j l : PTm k) : PTm k :=
  rem (carryDotSum P C M A n i j l) (modulus P)
ipra_subst dotCoordinate [subst_ap2, subst_carryDotSum, modulus, subst_fstT, subst_sndT]

private def dotVectorBody : PTm 2 :=
  let x := fstT (var 1)
  let indices := sndT (var 1)
  dotCoordinate (field x 0) (field x 1) (field x 2) (field x 3) (field x 4)
    (fstT indices) (sndT indices) (var 0)

private def dotVector (d x i j : PTm k) : PTm k := sequence dotVectorBody d (pairT x (pairT i j))
ipra_subst dotVector [subst_sequence, subst_pairT]

private theorem dot_vector_at (P C M A n i j l : PTm k) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (dotVector (width P) (matrixData P C M A n) i j) l ≐ dotCoordinate P C M A n i j l := by
  refine (sequence_decode dotVectorBody hl).eqTrans ?_
  simp only [dotVectorBody, inst2, subst_dotCoordinate, subst_field, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  let x := matrixData P C M A n
  have data := fst_pair (Γ := Γ) x (pairT i j)
  have ij := snd_pair (Γ := Γ) x (pairT i j)
  have read (r : Fin 5) : Γ ⊢[PRAAx] field (fstT (pairT x (pairT i j))) r ≐ ![P,C,M,A,n] r := by
    have project : Γ ⊢[PRAAx] field (fstT (pairT x (pairT i j))) r ≐ field x r := by
      ipra_congr (field (var 0) r : PTm 1) with [data] using [subst_field]
    exact project.eqTrans (field_at P C M A n r)
  ipra_congr (dotCoordinate (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [read 0, read 1, read 2, read 3, read 4, ij.fstE, ij.sndE, .eqRefl l]

private def prodCellBody : PTm 3 := dotVector (width (field (var 2) 0)) (var 2) (var 0) (var 1)

/-- Multiply packed matrices with independent row, inner and column bounds. -/
def residueMatrixProductDims (P C M A rows n r : PTm k) : PTm k :=
  table prodCellBody rows r (matrixData P C M A n)

ipra_subst residueMatrixProductDims [subst_table, subst_matrixData]

/-- Read any live coordinate using the actual inner summation width. -/
theorem residue_matrix_product_dims_at (P C M A rows n r i j l : PTm k)
    (hi : Γ ⊢[PRAAx] lt i rows) (hj : Γ ⊢[PRAAx] lt j r) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (cell (residueMatrixProductDims P C M A rows n r) i j) l ≐
      rem (carryDotSum P C M A n i j l) (modulus P) := by
  let x := matrixData P C M A n
  have atCell : Γ ⊢[PRAAx] cell (residueMatrixProductDims P C M A rows n r) i j ≐ dotVector (width P) x i j := by
    refine (table_lookup prodCellBody rows r x i j hi hj).eqTrans ?_
    simp only [prodCellBody, subst_dotVector, width, subst_fstT, subst_sndT, subst_field, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    ipra_congr (dotVector (width (var 0)) (var 1) (var 2) (var 3) : PTm 4)
      with [field_at P C M A n 0, .eqRefl x, .eqRefl i, .eqRefl j]
  exact (entry_congr atCell (.eqRefl l)).eqTrans (dot_vector_at P C M A n i j l hl)

/-- Apply a square coefficient matrix on the left of a family
whose number of projected coordinates can differ from its size. -/
def residueMatrixProductRect (P C M A n r : PTm k) : PTm k :=
  residueMatrixProductDims P C M A n n r

ipra_subst residueMatrixProductRect [subst_residueMatrixProductDims]

/-- Read any live coordinate of the exact rectangular product. -/
theorem residue_matrix_product_rect_at (P C M A n r i j l : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j r) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (cell (residueMatrixProductRect P C M A n r) i j) l ≐
      rem (carryDotSum P C M A n i j l) (modulus P) :=
  residue_matrix_product_dims_at P C M A n n r i j l hi hj hl

/-- Ordinary square matrix multiplication over the packet's finite
residue algebra, preserving the original row and column orders. -/
def residueMatrixProduct (P C M A n : PTm k) : PTm k := residueMatrixProductRect P C M A n n

ipra_subst residueMatrixProduct [subst_residueMatrixProductRect]

/-- Read any live coordinate of the exact packed matrix product. -/
theorem residue_matrix_product_at (P C M A n i j l : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    Γ ⊢[PRAAx] entry (cell (residueMatrixProduct P C M A n) i j) l ≐
      rem (carryDotSum P C M A n i j l) (modulus P) :=
  residue_matrix_product_rect_at P C M A n n i j l hi hj hl

/-- Applying the literal carrying coefficients by ordinary matrix
multiplication gives the original scaled carry at every live coordinate. -/
theorem monic_scaled_carry_product_readback (q D F S A a n c i j l : PTm k)
    (hq : Γ ⊢[PRAAx] le two q) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] lt F (pw q D))
    (hi : Γ ⊢[PRAAx] lt i n) (hj : Γ ⊢[PRAAx] lt j n) :
    let C := monicProductWord q D F
    let P := rawPacketFromTensor q D C S
    let p := choosePivot P C (sourceColumn A n c) n
    let M := carryColumn P C A a n c
    (Γ ⊢[PRAAx] lt p n) →
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] entry (cell (residueMatrixProduct P C M A n) i j) l ≐
      entry (cell (scaledCarryTable P C A a n c) i j) l) := by
  intro C P p M hp hl
  exact (residue_matrix_product_at P C M A n i j l hi hj hl).eqTrans
    (monic_scaled_carry_matrix_action_at q D F S A a n c i j l hq hD hF hi hj hp hl).eqSymm

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthResidueMatrixProduct
