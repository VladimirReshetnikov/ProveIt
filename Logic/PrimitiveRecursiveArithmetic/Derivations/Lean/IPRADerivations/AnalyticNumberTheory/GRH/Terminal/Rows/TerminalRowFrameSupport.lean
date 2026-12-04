import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowCoordinateSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowRightMapMask

/-!
# Invariance of the ambient support product

The finite cuts are unchanged when a coordinate presentation preserves
the computed ranks of the same ambient row subsets.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowFrameSupport

open_ipra exports
open TerminalRowCoordinateSupport (ambientData subst_ambientData ambientCutB ambient_cut_at ambientOmegaProduct
    coordinateTable ambientWeightB ambient_product_le_coordinate_support)
open TerminalRowExtensionBound (selectionData)
open TerminalRowMinorSupport (minorSupportWeightB)
open LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound (factorial)
open TerminalRowSpanWeight (validityData)
open TerminalRowRejectedMask (omega_attained)
open TerminalRowRightMapMask (rank_masked_right_map_eq_of_right_inverse)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap subst_rightMap right_map_shape)
open LeanProofs.IPRA.Analysis.GaussianRationalRightInverseRank (identityCells subst_identityCells)
open TerminalRowSupportMinimum (omega winner omittedWeight omega_le_omitted maskedRows subst_maskedRows eligible)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (shape subst_shape)
open LeanProofs.IPRA.Analysis.GaussianRationalRankNullityCriterion (rank subst_rank)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The two ambient presentations compute the same rank on every subset. -/
def maskRanksEqual (B C b V : PTm n) : Fm PTm n :=
  .all (lt (var 0) (pw (succ one) (Syn.shift b)) ⟶
    rank (maskedRows (Syn.shift B) (Syn.shift b) (Syn.shift V) (var 0)) (Syn.shift b) (Syn.shift V) ≐
      rank (maskedRows (Syn.shift C) (Syn.shift b) (Syn.shift V) (var 0)) (Syn.shift b) (Syn.shift V))

ipra_subst maskRanksEqual [subst_rank, subst_maskedRows, pw, subst_ap2, one, ConciseIPRA.PTm.subst_succ,
  ConciseIPRA.PTm.subst_zero, Syn.subst_shift, Syn.shift_subst]

private theorem mask_rank_at {B C b V m : PTm n} (h : Γ ⊢[PRAAx] maskRanksEqual B C b V)
    (hm : Γ ⊢[PRAAx] lt m (pw (succ one) b)) :
    Γ ⊢[PRAAx] rank (maskedRows B b V m) b V ≐ rank (maskedRows C b V m) b V := by
  have inst := h.allE m
  have rule : Γ ⊢[PRAAx] lt m (pw (succ one) b) ⟶
      rank (maskedRows B b V m) b V ≐ rank (maskedRows C b V m) b V := by
    simpa only [Fm.subst_imp, Fm.subst_eq, subst_lt, subst_rank, subst_maskedRows, pw, subst_ap2, one,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using inst
  exact .impE rule hm

private theorem omega_le_of_mask_rank_eq (w : PTm 2) (B C b V q x : PTm n)
    (hC : Γ ⊢[PRAAx] shape C b V) (hq : Γ ⊢[PRAAx] le q V)
    (he : Γ ⊢[PRAAx] maskRanksEqual B C b V) :
    Γ ⊢[PRAAx] le (omega w B b V q x) (omega w C b V q x) := by
  let m := winner w C b V q x
  have winnerCert := omega_attained w C b V q x hC hq
  have acceptable : Γ ⊢[PRAAx] eligible B b V q m :=
    le_congr (mask_rank_at he winnerCert.andE₁).eqSymm (.eqRefl _) winnerCert.andE₂.andE₁
  exact le_congr (.eqRefl _) winnerCert.andE₂.andE₂
    (omega_le_omitted w B b V q x m winnerCert.andE₁ acceptable)

/-- Every weighted cut is invariant under equality of the masked ranks. -/
theorem omega_eq_of_mask_rank_eq (w : PTm 2) (B C b V q x : PTm n)
    (hB : Γ ⊢[PRAAx] shape B b V) (hC : Γ ⊢[PRAAx] shape C b V) (hq : Γ ⊢[PRAAx] le q V)
    (he : Γ ⊢[PRAAx] maskRanksEqual B C b V) :
    Γ ⊢[PRAAx] omega w B b V q x ≐ omega w C b V q x := by
  have flip : Γ ⊢[PRAAx] maskRanksEqual C B b V :=
    .allI (.impI ((.impE he.allOpen.wk Prf.hyp0 : _ ⊢[PRAAx] _ ≐ _).eqSymm))
  exact le_antisymm (omega_le_of_mask_rank_eq w B C b V q x hC hq he)
    (omega_le_of_mask_rank_eq w C B b V q x hB hq flip)

/-- All ambient products agree when the corresponding subset ranks agree. -/
theorem ambient_product_eq_of_mask_rank_eq (w : PTm 2) (B C b V N x : PTm n)
    (hB : Γ ⊢[PRAAx] shape B b V) (hC : Γ ⊢[PRAAx] shape C b V) (hNV : Γ ⊢[PRAAx] le N V)
    (he : Γ ⊢[PRAAx] maskRanksEqual B C b V) :
    Γ ⊢[PRAAx] ambientOmegaProduct w B b V N x ≐ ambientOmegaProduct w C b V N x := by
  refine prod_congr_bounded (ambientCutB w) (ambientCutB w) _ _ N (.allI (.impI ?_))
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  have bShape : Γ.map Fm.shift ⊢[PRAAx] shape (Syn.shift B) (Syn.shift b) (Syn.shift V) := by
    simpa only [Fm.shift, Syn.shift, subst_shape] using hB.shift
  have cShape : Γ.map Fm.shift ⊢[PRAAx] shape (Syn.shift C) (Syn.shift b) (Syn.shift V) := by
    simpa only [Fm.shift, Syn.shift, subst_shape] using hC.shift
  have rankEq : Γ.map Fm.shift ⊢[PRAAx] maskRanksEqual (Syn.shift B) (Syn.shift C) (Syn.shift b) (Syn.shift V) := by
    simpa only [Fm.shift, Syn.shift, subst_maskRanksEqual] using he.shift
  have hq : Δ ⊢[PRAAx] le (monus (Syn.shift N) (var 0)) (Syn.shift V) :=
    le_trans (Common.monus_le_self _ _) (Order.shift_le hNV).wk
  have cutEq := omega_eq_of_mask_rank_eq (Γ := Δ) w (Syn.shift B) (Syn.shift C) (Syn.shift b)
    (Syn.shift V) (monus (Syn.shift N) (var 0)) (Syn.shift x) bShape.wk cShape.wk hq rankEq.wk
  have left := ambient_cut_at (Γ := Δ) w zero (Syn.shift B) (Syn.shift b) (Syn.shift V) (Syn.shift N)
    (Syn.shift x) (var 0)
  have right := ambient_cut_at (Γ := Δ) w zero (Syn.shift C) (Syn.shift b) (Syn.shift V) (Syn.shift N)
    (Syn.shift x) (var 0)
  simpa only [Δ, Syn.shift, validityData, subst_pairT, subst_ambientData, ConciseIPRA.PTm.subst_zero]
    using left.eqTrans (cutEq.eqTrans right.eqSymm)

/-- The original ambient product bounds the minors in any presentation preserving the masked ranks. -/
theorem ambient_product_le_frame_support_of_mask_rank_eq (w : PTm 2) (B C b V N x : PTm n)
    (hB : Γ ⊢[PRAAx] shape B b V) (hC : Γ ⊢[PRAAx] shape C b V) (hNV : Γ ⊢[PRAAx] le N V)
    (hb : Γ ⊢[PRAAx] le one b) (he : Γ ⊢[PRAAx] maskRanksEqual B C b V) :
    Γ ⊢[PRAAx] le (ambientOmegaProduct w B b V N x)
      (factorial N * ap2 (sumF (minorSupportWeightB (ambientWeightB w))) (pw b N)
        (pairT (coordinateTable C b N)
          (selectionData b N (validityData (coordinateTable C b N) b N (ambientData C V x))))) :=
  le_congr (ambient_product_eq_of_mask_rank_eq w B C b V N x hB hC hNV he).eqSymm (.eqRefl _)
    (ambient_product_le_coordinate_support w C b V N x hC hNV hb)

/-- A square coordinate change with a certified right inverse preserves every masked rank. -/
theorem frame_mask_ranks (B T U b V : PTm n)
    (hB : Γ ⊢[PRAAx] shape B b V) (hframe : Γ ⊢[PRAAx] identityCells (rightMap T U V V V) V) :
    Γ ⊢[PRAAx] maskRanksEqual B (rightMap B T b V V) b V := by
  refine .allI (.impI ?_)
  have shape' : Γ.map Fm.shift ⊢[PRAAx] shape (Syn.shift B) (Syn.shift b) (Syn.shift V) := by
    simpa only [Fm.shift, Syn.shift, subst_shape] using hB.shift
  have frame' : Γ.map Fm.shift ⊢[PRAAx]
      identityCells (rightMap (Syn.shift T) (Syn.shift U) (Syn.shift V) (Syn.shift V) (Syn.shift V)) (Syn.shift V) := by
    simpa only [Fm.shift, Syn.shift, subst_identityCells, subst_rightMap] using hframe.shift
  simpa only [Syn.shift, subst_rightMap] using
    (rank_masked_right_map_eq_of_right_inverse (Syn.shift B) (Syn.shift T) (Syn.shift U)
      (Syn.shift b) (Syn.shift V) (Syn.shift V) (var 0) shape'.wk frame'.wk).eqSymm

/-- The product computed on the unchanged ambient rows bounds the first-coordinate
minors in any numerical frame with a certified right inverse. -/
theorem ambient_product_le_framed_support (w : PTm 2) (B T U b V N x : PTm n)
    (hB : Γ ⊢[PRAAx] shape B b V) (hNV : Γ ⊢[PRAAx] le N V) (hb : Γ ⊢[PRAAx] le one b)
    (hframe : Γ ⊢[PRAAx] identityCells (rightMap T U V V V) V) :
    Γ ⊢[PRAAx] le (ambientOmegaProduct w B b V N x)
      (factorial N * ap2 (sumF (minorSupportWeightB (ambientWeightB w))) (pw b N)
        (pairT (coordinateTable (rightMap B T b V V) b N)
          (selectionData b N (validityData (coordinateTable (rightMap B T b V V) b N) b N
            (ambientData (rightMap B T b V V) V x))))) :=
  ambient_product_le_frame_support_of_mask_rank_eq w B (rightMap B T b V V) b V N x hB
    (right_map_shape B T b V V) hNV hb (frame_mask_ranks B T U b V hB hframe)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowFrameSupport
