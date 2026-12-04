import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowMinor
import IPRADerivations.Analysis.RationalArithmetic.Spans.Membership.GaussianRationalOriginalSpanMembership
import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarDeterminantFullRank

/-!
# Exact row-span test for a terminal extension

Run exact span membership on the rectangular table of selected rows.
The complement of the computed membership test recognizes an extension
outside the span. A vector annihilating the selected rows certifies such
an extension whenever its pairing with the proposed row is nonzero.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowSpanExtension

open_ipra exports
open LeanProofs.IPRA.Analysis
open TerminalRowMinor (rowMinor rowSelectionTable subst_rowSelectionTable)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table_length table_row_length)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero subst_qzero)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode_congr recode_eq)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qzero_canonical)
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (sum_zero_of_terms)
open LeanProofs.IPRA.Analysis.GaussianRationalValueEquality (equal_values_of_recode_equal)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant (scalarDet)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantFullRank (scalar_det_nonzero_of_trivial_kernel)
open LeanProofs.IPRA.Analysis.GaussianRationalRankNullityCriterion (hasNonzeroNull zeroVector zero_vector_at)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (shape nullRows)
open LeanProofs.IPRA.Analysis.GaussianRationalRowSpan (vectorDot membership_zero membership subst_membership rowCombination combination_lookup
    columnBody columnData subst_columnData column_body_at)
open LeanProofs.IPRA.Analysis.GaussianSuperellipticSubspaceFromSpan (hasCoefficients)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode sequence_length subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (subst_length)
open LeanProofs.IPRA.Foundations.BoundedReflection (one_ne_zero)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact rectangular selection always has the required shape. -/
theorem row_selection_shape (A P R N : PTm n) : Γ ⊢[PRAAx] shape (rowSelectionTable A P R N) R N := by
  refine .andI (table_length _ _ _ _) (.allI (.impI ?_))
  simp only [Syn.shift, subst_rowSelectionTable]
  exact table_row_length _ _ _ _ _ Prf.hyp0

/-- The complement of exact membership for the proposed row in the selected span. -/
def rowExtensionBit (A P R N r : PTm n) : PTm n :=
  monus one (GaussianRationalOriginalSpanMembership.test (rowSelectionTable A P R N) R N (entry A r))

ipra_subst rowExtensionBit [subst_rowSelectionTable, GaussianRationalOriginalSpanMembership.subst_test, subst_entry]

/-- The computed extension indicator takes only the values zero and one. -/
theorem row_extension_bit_cases (A P R N r : PTm n) :
    Γ ⊢[PRAAx] (rowExtensionBit A P R N r ≐ zero) ⋎ (rowExtensionBit A P R N r ≐ one) := by
  refine .orE (GaussianRationalReducedSpanMembership.test_cases (rowSelectionTable A P R N) R N (entry A r))
    (.orI₂ ?_) (.orI₁ ?_)
  · exact (congrMonus (.eqRefl _) Prf.hyp0).eqTrans (monus_zero _)
  · exact (congrMonus (.eqRefl _) Prf.hyp0).eqTrans (monus_self _)

/-- The extension indicator exactly detects failure of the finite coefficient existential. -/
theorem row_extension_reflection (A P R N r : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (rowExtensionBit A P R N r ≐ one)
      (neg (hasCoefficients (rowSelectionTable A P R N) R N (entry A r))) := by
  let T := rowSelectionTable A P R N
  let v := entry A r
  let check := GaussianRationalOriginalSpanMembership.test T R N v
  have rule := GaussianRationalOriginalSpanMembership.test_iff (Γ := Γ) T R N v (row_selection_shape A P R N)
  refine .andI (.impI (.impI ?_)) (.impI ?_)
  · have accept : hasCoefficients T R N v :: (rowExtensionBit A P R N r ≐ one) :: Γ ⊢[PRAAx] check ≐ one :=
      rule.wk.wk.iffMpr Prf.hyp0
    have rejected : _ :: _ :: Γ ⊢[PRAAx] rowExtensionBit A P R N r ≐ zero :=
      (congrMonus (.eqRefl one) accept).eqTrans (monus_self _)
    exact one_ne_zero _ (Prf.hyp1.eqSymm.eqTrans rejected)
  · have outside : neg (hasCoefficients T R N v) :: Γ ⊢[PRAAx] neg (hasCoefficients T R N v) := Prf.hyp0
    refine .orE (GaussianRationalReducedSpanMembership.test_cases T R N v) ?_ ?_
    · exact (congrMonus (.eqRefl one) (show _ :: _ :: Γ ⊢[PRAAx] check ≐ zero from Prf.hyp0)).eqTrans
        (monus_zero _)
    · exact .botE _ (.impE outside.wk (rule.wk.wk.iffMp Prf.hyp0))

/-- The rejected rows are exactly the rows with coefficients in the current span. -/
theorem row_extension_rejected_iff_member (A P R N r : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (rowExtensionBit A P R N r ≐ zero)
      (hasCoefficients (rowSelectionTable A P R N) R N (entry A r)) := by
  let T := rowSelectionTable A P R N
  let v := entry A r
  let test := GaussianRationalOriginalSpanMembership.test T R N v
  let e := rowExtensionBit A P R N r
  have rule := GaussianRationalOriginalSpanMembership.test_iff (Γ := Γ) T R N v
    (row_selection_shape A P R N)
  refine .andI (.impI ?_) (.impI ?_)
  · have rejected : (e ≐ zero) :: Γ ⊢[PRAAx] e ≐ zero := Prf.hyp0
    refine .orE (GaussianRationalReducedSpanMembership.test_cases T R N v) ?_ ?_
    · have miss : (test ≐ zero) :: (e ≐ zero) :: Γ ⊢[PRAAx] test ≐ zero := Prf.hyp0
      have pass : _ :: _ :: Γ ⊢[PRAAx] e ≐ one := Common.monus_one_of_zero miss
      exact one_ne_zero _ (pass.eqSymm.eqTrans rejected.wk)
    · exact rule.wk.wk.iffMp Prf.hyp0
  · have member : hasCoefficients T R N v :: Γ ⊢[PRAAx] hasCoefficients T R N v := Prf.hyp0
    exact (congrMonus (.eqRefl one) (rule.wk.iffMpr member)).eqTrans (monus_self one)

/-- A nonzero pairing with a null vector for the selected rows certifies an actual extension. -/
theorem row_extension_bit_of_visible (A P R N r l : PTm n)
    (kernel : Γ ⊢[PRAAx] nullRows (rowSelectionTable A P R N) R N l)
    (visible : Γ ⊢[PRAAx] neg (vectorDot N (entry A r) l ≐ qzero)) :
    Γ ⊢[PRAAx] rowExtensionBit A P R N r ≐ one := by
  let T := rowSelectionTable A P R N
  let v := entry A r
  refine .orE (GaussianRationalReducedSpanMembership.test_cases T R N v) ?_ ?_
  · exact (congrMonus (.eqRefl one) Prf.hyp0).eqTrans (monus_zero _)
  · have member := GaussianRationalOriginalSpanMembership.test_sound
      (Γ := (GaussianRationalOriginalSpanMembership.test T R N v ≐ one) :: Γ) T R N v Prf.hyp0
    exact .botE _ (.impE visible.wk (membership_zero T R N _ v l member kernel.wk))

private def zeroCoefficients (R : PTm n) : PTm n := sequence (qzero : PTm 2) R zero

ipra_subst zeroCoefficients [subst_sequence]

private theorem zero_combination_at (A R N j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (rowCombination A R N (zeroCoefficients R)) j ≐ qzero := by
  refine (combination_lookup A R N (zeroCoefficients R) j hj).eqTrans ?_
  refine sum_zero_of_terms columnBody R (columnData A (zeroCoefficients R) j) (.allI (.impI ?_))
  simp only [Syn.shift, subst_columnData, subst_zeroCoefficients]
  let Δ := lt (var 0) (Syn.shift R) :: Γ.map Fm.shift
  have coefficient : Δ ⊢[PRAAx] entry (zeroCoefficients (Syn.shift R)) (var 0) ≐ qzero := by
    simpa only [zeroCoefficients, inst2, subst_qzero] using
      sequence_decode (Γ := Δ) (qzero : PTm 2) (x := zero) Prf.hyp0
  exact (column_body_at (Syn.shift A) (zeroCoefficients (Syn.shift R)) (Syn.shift j) (var 0)).eqTrans
    ((qmul_congr coefficient (.eqRefl _)).eqTrans (qmul_zero_left _))

/-- A row with zero values has the explicit all-zero coefficients in the selected span. -/
theorem zero_vector_has_coefficients (A R N v : PTm n) (hv : Γ ⊢[PRAAx] zeroVector v N) :
    Γ ⊢[PRAAx] hasCoefficients A R N v := by
  let C := zeroCoefficients R
  have len : Γ ⊢[PRAAx] Foundations.SequenceComposition.length C ≐ R := sequence_length _ _ _
  have mem : Γ ⊢[PRAAx] membership A R N C v := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    have hv' : Δ ⊢[PRAAx] zeroVector (Syn.shift v) (Syn.shift N) := by
      simpa only [Fm.shift, Syn.shift, GaussianRationalRankNullityCriterion.subst_zeroVector]
        using hv.shift.wk
    have left := zero_vector_at (Syn.shift v) (Syn.shift N) (var 0) hv' Prf.hyp0
    have right := zero_combination_at (Γ := Δ) (Syn.shift A) (Syn.shift R) (Syn.shift N) (var 0) Prf.hyp0
    simpa only [Δ, C, Syn.shift, subst_zeroCoefficients] using
      equal_values_of_recode_equal _ _ (left.eqTrans
        (((recode_congr right).eqTrans (recode_eq qzero qzero_canonical)).eqSymm))
  refine .exI C ?_
  simpa only [hasCoefficients, Fm.subst_and, Fm.subst_eq, subst_length, subst_membership,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using Prf.andI len mem

/-- The actual square selection has nonzero determinant when it has no nonzero null vector. -/
theorem row_minor_nonzero_of_trivial_kernel (A P N : PTm n)
    (h : Γ ⊢[PRAAx] neg (hasNonzeroNull (rowMinor A P N) N N)) :
    Γ ⊢[PRAAx] neg (scalarDet (rowMinor A P N) N ≐ qzero) :=
  scalar_det_nonzero_of_trivial_kernel _ _ (row_selection_shape A P N N) h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowSpanExtension
