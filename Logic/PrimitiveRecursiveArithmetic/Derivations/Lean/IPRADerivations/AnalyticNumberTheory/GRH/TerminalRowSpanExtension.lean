import IPRADerivations.AnalyticNumberTheory.GRH.TerminalRowMinor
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
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qzero)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant (scalarDet)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantFullRank (scalar_det_nonzero_of_trivial_kernel)
open LeanProofs.IPRA.Analysis.GaussianRationalRankNullityCriterion (hasNonzeroNull)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (shape nullRows)
open LeanProofs.IPRA.Analysis.GaussianRationalRowSpan (vectorDot membership_zero)
open LeanProofs.IPRA.Analysis.GaussianSuperellipticSubspaceFromSpan (hasCoefficients)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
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

/-- The actual square selection has nonzero determinant when it has no nonzero null vector. -/
theorem row_minor_nonzero_of_trivial_kernel (A P N : PTm n)
    (h : Γ ⊢[PRAAx] neg (hasNonzeroNull (rowMinor A P N) N N)) :
    Γ ⊢[PRAAx] neg (scalarDet (rowMinor A P N) N ≐ qzero) :=
  scalar_det_nonzero_of_trivial_kernel _ _ (row_selection_shape A P N N) h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowSpanExtension
