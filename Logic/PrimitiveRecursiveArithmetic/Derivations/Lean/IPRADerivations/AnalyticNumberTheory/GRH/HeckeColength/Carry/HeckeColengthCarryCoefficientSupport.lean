import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Carry.HeckeColengthCarryScale
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueZeroFold

/-!
# Exact support of the original coefficient matrix action

The literal carrying matrix has at most two live terms in any row of
its matrix product with the source table.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryCoefficientSupport

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedProducts (productTable subst_productTable)
open HeckeColengthPivotMatrix (sourceColumn pivotMatrix pivot_other_column_at zeroVector)
open HeckeColengthPivotSelection (choosePivot carryColumn)
open HeckeColengthResidueAlgebra (productVector subst_productVector)
open HeckeColengthResidueZeroFold (packed_zero_coordinates product_vector_zero)
open TerminalJetResidueProducts (zero_coordinates_at zero_coordinates_congr)

set_option autoImplicit false
set_option maxHeartbeats 550000

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- One exact summand of the finite residue matrix product. -/
def carryDotTerm (P C M A i j s l : PTm k) : PTm k :=
  entry (productVector (modulus P) (productTable P C) (width P) (cell M i s) (cell A s j)) l

ipra_subst carryDotTerm [subst_entry, subst_productVector, subst_fstT, subst_sndT, subst_productTable,
  subst_cell, modulus, width]

private theorem dot_term_congr (P C M A i j l : PTm k) {s t : PTm k} (h : Γ ⊢[PRAAx] s ≐ t) :
    Γ ⊢[PRAAx] carryDotTerm P C M A i j s l ≐ carryDotTerm P C M A i j t l := by
  ipra_congr (carryDotTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [.eqRefl P, .eqRefl C, .eqRefl M, .eqRefl A, .eqRefl i, .eqRefl j, h, .eqRefl l]

private theorem dot_term_zero (P C F X a n p i j s l : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hs : Γ ⊢[PRAAx] lt s n) (hl : Γ ⊢[PRAAx] lt l (width P))
    (offDiag : Γ ⊢[PRAAx] neg (i ≐ s))
    (offPivot : Γ ⊢[PRAAx] neg (s ≐ p)) :
    Γ ⊢[PRAAx] carryDotTerm P C (pivotMatrix P C F a p n) X i j s l ≐ zero := by
  let M := pivotMatrix P C F a p n
  let d := width P
  have cellZero : Γ ⊢[PRAAx] cell M i s ≐ zeroVector P :=
    (pivot_other_column_at P C F a p n i s hi hs offPivot).eqTrans (sel_zero (eqb_of_ne offDiag))
  have zeroCoord := zero_coordinates_congr d cellZero.eqSymm (packed_zero_coordinates (modulus P) d)
  have productZero := product_vector_zero (modulus P) (productTable P C) d (cell M i s) (cell X s j) (.orI₁ zeroCoord)
  exact zero_coordinates_at _ d l productZero hl

private theorem ne_flip {s t : PTm k} (h : Γ ⊢[PRAAx] neg (s ≐ t)) :
    Γ ⊢[PRAAx] neg (t ≐ s) := .impI (h.wk.impE Prf.hyp0.eqSymm)

/-- A summand supported on at most two indices is a sum of the two
corresponding delta terms, counting a shared index once. -/
theorem carry_dot_term_two_indices (P C M X i p j s l : PTm k)
    (outside : Γ ⊢[PRAAx] neg (s ≐ i) ⟶ neg (s ≐ p) ⟶ carryDotTerm P C M X i j s l ≐ zero) :
    let atIndex t := carryDotTerm P C M X i j t l
    Γ ⊢[PRAAx] atIndex s ≐ eqb s i * sel (eqb i p) zero (atIndex i) + eqb s p * atIndex p := by
  intro atIndex
  let diag := sel (eqb i p) zero (atIndex i)
  refine .orE (eq_or_ne s p) ?_ ?_
  · let Δ := (s ≐ p) :: Γ
    have atPivot : Δ ⊢[PRAAx] s ≐ p := Prf.hyp0
    have rowZero : Δ ⊢[PRAAx] eqb s i * diag ≐ zero := by
      refine .orE (eq_or_ne i p) ?_ ?_
      · have masked : (i ≐ p) :: Δ ⊢[PRAAx] diag ≐ zero := sel_one (eqb_of_eq Prf.hyp0)
        exact (congrMul (.eqRefl (eqb s i)) masked).eqTrans (mul_zero _)
      · have away : neg (i ≐ p) :: Δ ⊢[PRAAx] neg (s ≐ i) :=
          .impI (Prf.hyp1.impE (Prf.hyp0.eqSymm.eqTrans atPivot.wk.wk))
        exact (congrMul (eqb_of_ne away) (.eqRefl diag)).eqTrans (zero_mul _)
    have pivotTerm := (congrMul (eqb_of_eq atPivot) (.eqRefl (atIndex p))).eqTrans (one_mul _)
    have right := (congrAdd rowZero pivotTerm).eqTrans (zero_add _)
    exact (dot_term_congr P C M X i j l atPivot).eqTrans right.eqSymm
  · let Δ := neg (s ≐ p) :: Γ
    have offPivot : Δ ⊢[PRAAx] neg (s ≐ p) := Prf.hyp0
    have pivotZero := (congrMul (eqb_of_ne offPivot) (.eqRefl (atIndex p))).eqTrans (zero_mul _)
    refine .orE (eq_or_ne s i) ?_ ?_
    · let Λ := (s ≐ i) :: Δ
      have atRow : Λ ⊢[PRAAx] s ≐ i := Prf.hyp0
      have away : Λ ⊢[PRAAx] neg (i ≐ p) := .impI (offPivot.wk.wk.impE (atRow.wk.eqTrans Prf.hyp0))
      have masked : Λ ⊢[PRAAx] diag ≐ atIndex i := sel_zero (eqb_of_ne away)
      have rowTerm := (congrMul (eqb_of_eq atRow) masked).eqTrans (one_mul _)
      have right := (congrAdd rowTerm pivotZero.wk).eqTrans (add_zero _)
      exact (dot_term_congr P C M X i j l atRow).eqTrans right.eqSymm
    · have offRow : neg (s ≐ i) :: Δ ⊢[PRAAx] neg (s ≐ i) := Prf.hyp0
      have atZero := (outside.wk.wk.impE offRow).impE offPivot.wk
      have rowZero := (congrMul (eqb_of_ne offRow) (.eqRefl diag)).eqTrans (zero_mul _)
      have right := (congrAdd rowZero pivotZero.wk).eqTrans (zero_add zero)
      exact atZero.eqTrans right.eqSymm

/-- The exact carrying-product summand is supported on the row index
and the returned pivot. The diagonal term is counted once when they agree. -/
theorem fixed_pivot_coefficient_dot_support_on (P C F X a n p i j s l : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hs : Γ ⊢[PRAAx] lt s n) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    let M := pivotMatrix P C F a p n
    let atIndex t := carryDotTerm P C M X i j t l
    (Γ ⊢[PRAAx] atIndex s ≐ eqb s i * sel (eqb i p) zero (atIndex i) + eqb s p * atIndex p) := by
  intro M atIndex
  refine carry_dot_term_two_indices P C M X i p j s l (.impI (.impI ?_))
  exact dot_term_zero P C F X a n p i j s l hi.wk.wk hs.wk.wk hl.wk.wk (ne_flip Prf.hyp0.wk) Prf.hyp0

/-- The exact carrying-product summand is supported on the row index
and the returned pivot. The diagonal term is counted once when they agree. -/
theorem carry_coefficient_dot_support_on (P C A X a n c i j s l : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hs : Γ ⊢[PRAAx] lt s n) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    let p := choosePivot P C (sourceColumn A n c) n
    let M := carryColumn P C A a n c
    let atIndex t := carryDotTerm P C M X i j t l
    (Γ ⊢[PRAAx] atIndex s ≐ eqb s i * sel (eqb i p) zero (atIndex i) + eqb s p * atIndex p) := by
  exact fixed_pivot_coefficient_dot_support_on P C (sourceColumn A n c) X a n
    (choosePivot P C (sourceColumn A n c) n) i j s l hi hs hl

/-- The exact carrying-product summand is supported on the row index
and the returned pivot. The diagonal term is counted once when they agree. -/
theorem carry_coefficient_dot_support (P C A a n c i j s l : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hs : Γ ⊢[PRAAx] lt s n) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    let p := choosePivot P C (sourceColumn A n c) n
    let M := carryColumn P C A a n c
    let atIndex t := carryDotTerm P C M A i j t l
    (Γ ⊢[PRAAx] atIndex s ≐ eqb s i * sel (eqb i p) zero (atIndex i) + eqb s p * atIndex p) :=
  carry_coefficient_dot_support_on P C A A a n c i j s l hi hs hl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryCoefficientSupport
