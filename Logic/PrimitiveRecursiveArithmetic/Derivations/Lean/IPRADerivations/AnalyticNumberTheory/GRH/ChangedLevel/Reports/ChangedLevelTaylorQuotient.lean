import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelNamedEulerQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelTaylorPrimeVertex

/-!
# The full Euler correction at the original shared report vertex

Both Taylor schedules are the original retained programs. The factor
name uses the actual finite quotient mask at their common raw vertex.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelTaylorQuotient

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameEquivalence (crossEquivalent cross_to_diagonal cross_symm diagonal_refl cross_trans)
open GaussianNameArithmetic (multiplyF multiplyData multiply_equivalent)
open ChangedLevelTaylorPrimeVertex (taylorF data taylor_source_at_vertex)
open ChangedLevelNamedEulerQuotient (correctionF)
open ChangedLevelExponentPacket (changedIndex)
open ChangedLevelExponentPacketValidity (changedIndex_live)
open GeneratedExponentTables (count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def correctionData (q Q ordinal S H i j : PTm n) : PTm n :=
  ChangedLevelNamedEulerQuotient.correctionData q Q ordinal i S j (S*H) S

def productF : PR 2 := multiplyF taylorF correctionF

def productData (q Q ordinal J S H i j : PTm n) : PTm n :=
  multiplyData taylorF correctionF (data q ordinal J S H i j) (correctionData q Q ordinal S H i j)

/-- At every actual shared report vertex, multiply the source Taylor
name by the full correction to obtain the induced Taylor name. -/
theorem quotient_at_vertex (q Q ordinal J K S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hQ : Γ ⊢[PRAAx] le one Q) (hd : Γ ⊢[PRAAx] dvd q Q)
    (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (num 32*i))
    (hr : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hK : Γ ⊢[PRAAx] le H (K+num 8)) :
    Γ ⊢[PRAAx] crossEquivalent taylorF productF
      (data Q (changedIndex q Q ordinal) K S H i j) (productData q Q ordinal J S H i j) := by
  let o := changedIndex q Q ordinal
  let stride : PTm n := num 16
  let rawF := RawCharacterStridedName.nameF
  let x := RawCharacterStridedName.data q ordinal i S j (S*H) S H stride
  let y := RawCharacterStridedName.data Q o i S j (S*H) S H stride
  let v := data q ordinal J S H i j
  let w := data Q o K S H i j
  let e := correctionData q Q ordinal S H i j
  have hpos := Common.pos_of_one_le hQ
  have hi := (changedIndex_live (Common.pos_of_one_le hq) hpos hd ho).andE₁
  have left : Γ ⊢[PRAAx] le S ((two*stride)*i) := le_congr (.eqRefl _) (by dsimp only [stride]; ipra_ring) hl
  have src : Γ ⊢[PRAAx] RawCharacterStridedName.source q ordinal i S j (S*H) S H stride :=
    .andI hq (.andI ho (.andI hS (.andI left (.andI hS
      (.andI (RetainedWideVertexAgreement.vertex_ordinate_bound S H j hS hj) (Common.one_le_succ (num 15)))))))
  have rawSource := RawCharacterStridedName.name_pointCN q ordinal i S j (S*H) S H stride src
  have factorPoint := ChangedLevelCorrectionName.name_pointCN q (quo Q q) ordinal i S j (S*H) S
    (.andI hq (.andI ho (.andI hS hS)))
  have srcTaylor := RetainedTaylorEvaluationName.name_pointCN q ordinal J
    (QuadraticRightBoxGrid.centeredVertex J S H i j) (taylor_source_at_vertex q ordinal J S H i j hq ho hS hl hr hj hJ)
  have srcEq : Γ ⊢[PRAAx] crossEquivalent taylorF rawF v x :=
    RetainedFullReportEvaluatorAgreement.cross_agreement_at_vertex q ordinal J S H i j hq ho hS hl hr hj hJ
  have dstEq : Γ ⊢[PRAAx] crossEquivalent taylorF rawF w y :=
    RetainedFullReportEvaluatorAgreement.cross_agreement_at_vertex Q o K S H i j hQ hi hS hl hr hj hK
  have rawStep := ChangedLevelNamedEulerQuotient.cross_agreement q Q ordinal i S j (S*H) S H stride hpos hd src
  have sameProduct := multiply_equivalent rawF taylorF correctionF correctionF x v e e
    rawSource srcTaylor factorPoint factorPoint
    (cross_to_diagonal _ _ _ _ (cross_symm _ _ _ _ srcEq)) (diagonal_refl correctionF e)
  exact cross_trans _ _ _ _ _ _ (cross_trans _ _ _ _ _ _ dstEq rawStep) sameProduct

theorem quotient_vertex_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    ((le one (var 0) ⋏ le one (var 1) ⋏ dvd (var 0) (var 1) ⋏ lt (var 2) (count (var 0)) ⋏
      le one (var 5) ⋏ le (var 5) (num 32*var 7) ⋏ le (var 7) (num 4*var 5) ⋏
      le (var 8) (two*(var 5*var 6)) ⋏ le (var 6) (var 3+num 8) ⋏ le (var 6) (var 4+num 8)) ⟶
      crossEquivalent taylorF productF
        (data (var 1) (changedIndex (var 0) (var 1) (var 2)) (var 4) (var 5) (var 6) (var 7) (var 8))
        (productData (var 0) (var 1) (var 2) (var 3) (var 5) (var 6) (var 7) (var 8))) := by
  apply closeUniv 9
  refine .impI ?_
  exact quotient_at_vertex (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8)
    Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelTaylorQuotient
