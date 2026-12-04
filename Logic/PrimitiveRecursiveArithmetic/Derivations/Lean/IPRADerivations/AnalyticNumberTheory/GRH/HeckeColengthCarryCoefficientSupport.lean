import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthCarryScale
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColengthResidueZeroFold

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
open HeckeColengthPivotMatrix (sourceColumn pivot_other_column_at zeroVector)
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

private theorem dot_term_zero (P C A a n c i j s l : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hs : Γ ⊢[PRAAx] lt s n) (hl : Γ ⊢[PRAAx] lt l (width P))
    (offDiag : Γ ⊢[PRAAx] neg (i ≐ s))
    (offPivot : Γ ⊢[PRAAx] neg (s ≐ choosePivot P C (sourceColumn A n c) n)) :
    Γ ⊢[PRAAx] carryDotTerm P C (carryColumn P C A a n c) A i j s l ≐ zero := by
  let p := choosePivot P C (sourceColumn A n c) n
  let Z := sourceColumn A n c
  let M := carryColumn P C A a n c
  let d := width P
  have cellZero : Γ ⊢[PRAAx] cell M i s ≐ zeroVector P :=
    (pivot_other_column_at P C Z a p n i s hi hs offPivot).eqTrans (sel_zero (eqb_of_ne offDiag))
  have zeroCoord := zero_coordinates_congr d cellZero.eqSymm (packed_zero_coordinates (modulus P) d)
  have productZero := product_vector_zero (modulus P) (productTable P C) d (cell M i s) (cell A s j) (.orI₁ zeroCoord)
  exact zero_coordinates_at _ d l productZero hl

private theorem ne_flip {s t : PTm k} (h : Γ ⊢[PRAAx] neg (s ≐ t)) :
    Γ ⊢[PRAAx] neg (t ≐ s) := .impI (h.wk.impE Prf.hyp0.eqSymm)

/-- The exact carrying-product summand is supported on the row index
and the returned pivot. The diagonal term is counted once when they agree. -/
theorem carry_coefficient_dot_support (P C A a n c i j s l : PTm k)
    (hi : Γ ⊢[PRAAx] lt i n) (hs : Γ ⊢[PRAAx] lt s n) (hl : Γ ⊢[PRAAx] lt l (width P)) :
    let p := choosePivot P C (sourceColumn A n c) n
    let M := carryColumn P C A a n c
    let atIndex t := carryDotTerm P C M A i j t l
    (Γ ⊢[PRAAx] atIndex s ≐ eqb s i * sel (eqb i p) zero (atIndex i) + eqb s p * atIndex p) := by
  intro p M atIndex
  let diag := sel (eqb i p) zero (atIndex i)
  refine .orE (eq_or_ne i p) ?_ ?_
  · let Δ := (i ≐ p) :: Γ
    have same : Δ ⊢[PRAAx] i ≐ p := Prf.hyp0
    have noDiag : Δ ⊢[PRAAx] diag ≐ zero := sel_one (eqb_of_eq same)
    refine .orE (eq_or_ne s p) ?_ ?_
    · have atPivot : (s ≐ p) :: Δ ⊢[PRAAx] s ≐ p := Prf.hyp0
      have right := congrAdd (congrMul (.eqRefl (eqb s i)) noDiag.wk)
        (congrMul (eqb_of_eq atPivot) (.eqRefl (atIndex p)))
      exact (dot_term_congr P C M A i j l atPivot).eqTrans
        ((right.eqTrans (by ipra_ring)).eqSymm)
    · let Λ := neg (s ≐ p) :: Δ
      have away : Λ ⊢[PRAAx] neg (s ≐ p) := Prf.hyp0
      have off : Λ ⊢[PRAAx] neg (i ≐ s) := .impI (away.wk.impE (Prf.hyp0.eqSymm.eqTrans same.wk.wk))
      have atZero := dot_term_zero P C A a n c i j s l hi.wk.wk hs.wk.wk hl.wk.wk off away
      have right := congrAdd (congrMul (.eqRefl (eqb s i)) noDiag.wk)
        (congrMul (eqb_of_ne away) (.eqRefl (atIndex p)))
      exact atZero.eqTrans ((right.eqTrans (by ipra_ring)).eqSymm)
  · let Δ := neg (i ≐ p) :: Γ
    have away : Δ ⊢[PRAAx] neg (i ≐ p) := Prf.hyp0
    have useDiag : Δ ⊢[PRAAx] diag ≐ atIndex i := sel_zero (eqb_of_ne away)
    refine .orE (eq_or_ne s p) ?_ ?_
    · let Λ := (s ≐ p) :: Δ
      have atPivot : Λ ⊢[PRAAx] s ≐ p := Prf.hyp0
      have off : Λ ⊢[PRAAx] neg (s ≐ i) := .impI (away.wk.wk.impE (Prf.hyp0.eqSymm.eqTrans atPivot.wk))
      have right := congrAdd (congrMul (eqb_of_ne off) (.eqRefl diag))
        (congrMul (eqb_of_eq atPivot) (.eqRefl (atIndex p)))
      exact (dot_term_congr P C M A i j l atPivot).eqTrans
        ((right.eqTrans (by ipra_ring)).eqSymm)
    · let Λ := neg (s ≐ p) :: Δ
      have offPivot : Λ ⊢[PRAAx] neg (s ≐ p) := Prf.hyp0
      refine .orE (eq_or_ne s i) ?_ ?_
      · have atRow : (s ≐ i) :: Λ ⊢[PRAAx] s ≐ i := Prf.hyp0
        have right := congrAdd (congrMul (eqb_of_eq atRow) useDiag.wk.wk)
          (congrMul (eqb_of_ne offPivot.wk) (.eqRefl (atIndex p)))
        exact (dot_term_congr P C M A i j l atRow).eqTrans
          ((right.eqTrans (by ipra_ring)).eqSymm)
      · have offRow : neg (s ≐ i) :: Λ ⊢[PRAAx] neg (s ≐ i) := Prf.hyp0
        have atZero := dot_term_zero P C A a n c i j s l hi.wk.wk.wk hs.wk.wk.wk hl.wk.wk.wk (ne_flip offRow) offPivot.wk
        have right := congrAdd (congrMul (eqb_of_ne offRow) (.eqRefl diag))
          (congrMul (eqb_of_ne offPivot.wk) (.eqRefl (atIndex p)))
        exact atZero.eqTrans ((right.eqTrans (by ipra_ring)).eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthCarryCoefficientSupport
