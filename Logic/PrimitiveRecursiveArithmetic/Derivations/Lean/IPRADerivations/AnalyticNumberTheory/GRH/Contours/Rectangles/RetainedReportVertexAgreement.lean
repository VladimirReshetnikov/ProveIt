import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedReportEvaluatorAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedWideVertexAgreement

/-!
# Original retained evaluator agreement on the common report mesh

The full inner-disk comparison applies at all original report vertices
with real part in [1/2,4]. The raw ordinate parameter is the actual
mesh height and both names use the original vertex data.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportVertexAgreement

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianNameEquivalence (crossEquivalent cross_data_congr)
open GaussianRationalMetric (bounded)
open GeneratedExponentTables (count)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorBudgets (anchor_positive)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedLocalEvaluatorAgreement (centeredQuery rawData)
open RetainedTaylorDegreeBudget (blockSize innerNumerator)
open RetainedWideVertexAgreement (query_eq_vertex vertex_ordinate_bound)
open RightGridVertexTranslation (centered_vertex_inner_disk)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem equivalent_inner_radius (J z : PTm n)
    (h : Γ ⊢[PRAAx] bounded z (monus (num 64*anchor J) one) (num 64)) :
    Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128) := by
  let A := anchor J
  let R := monus (num 64*A) one
  have hA := anchor_positive (Γ := Γ) J
  have h64 : Γ ⊢[PRAAx] le one (num 64*A) :=
    Common.one_le_mul _ _ (Common.one_le_succ (num 63)) hA
  have e : Γ ⊢[PRAAx] num 64*A ≐ one+R := eq_add_of_le h64
  have b : Γ ⊢[PRAAx] blockSize J ≐ two+(two*R) := by
    unfold blockSize
    exact (congrMul (pw_numeral 2 7) (.eqRefl A)).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] num 128*A ≐ two*(num 64*A)).eqTrans
        ((congrMul (.eqRefl two) e).eqTrans (by ipra_ring)))
  have er : Γ ⊢[PRAAx] innerNumerator J ≐ two*R :=
    (congrMonus b (.eqRefl _)).eqTrans (add_monus' _ _)
  have cap : Γ ⊢[PRAAx] le (R*num 128) (innerNumerator J*num 64) :=
    le_congr (by ipra_ring) (congrMul er.eqSymm (.eqRefl _)) (le_refl ((two*R)*num 64))
  exact bounded_radius_mono _ _ _ _ _ (Common.one_le_succ (num 63)) (Common.one_le_succ (num 127)) cap h

/-- The exact original Horner vertex and raw query agree on the common
report mesh, including the entire height interval at real part one half. -/
theorem cross_agreement_at_vertex (q ordinal J S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (two*i))
    (hr : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    Γ ⊢[PRAAx] crossEquivalent RetainedTaylorEvaluationName.nameF RawCharacterGrowingWeightName.nameF
      (RetainedTaylorEvaluationName.data q ordinal J (centeredVertex J S H i j)) (rawData q ordinal i S j (S*H) S H) := by
  let z := centeredQuery J i S j (S*H) S
  have e := query_eq_vertex J S H i j hS
  have left32 : Γ ⊢[PRAAx] le S (num 32*i) :=
    le_trans hl (mul_le_mul_right i (le_of_eq_add (d := num 30) (by ipra_ring)))
  have ordinate : Γ ⊢[PRAAx] le j (two*(H*S)) :=
    le_congr (.eqRefl _) (congrMul (.eqRefl _) (mul_comm _ _)) hj
  have hDisk := centered_vertex_inner_disk J S H i j hS left32 hr ordinate hH
  have hz : Γ ⊢[PRAAx] bounded z (innerNumerator J) (num 128) :=
    GaussianRationalReciprocal.bound_congr e.eqSymm (.eqRefl _) (.eqRefl _)
      (equivalent_inner_radius J _ hDisk)
  have hRaw : Γ ⊢[PRAAx] RawCharacterCauchyName.source q ordinal i S j (S*H) S H :=
    .andI hq (.andI ho (.andI hS (.andI hl (.andI hS (vertex_ordinate_bound S H j hS hj)))))
  have target := RetainedReportEvaluatorAgreement.cross_agreement q ordinal J i S j (S*H) S H (.andI hRaw hz)
  exact cross_data_congr _ _ _ _ _ _ (congrPairT (.eqRefl _) (congrPairT (.eqRefl _) e)) (.eqRefl _) target

theorem vertex_agreement_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    ((le one (var 0) ⋏ lt (var 1) (count (var 0)) ⋏ le one (var 3) ⋏
      le (var 3) (two*var 5) ⋏ le (var 5) (num 4*var 3) ⋏
      le (var 6) (two*(var 3*var 4)) ⋏ le (var 4) (var 2+num 8)) ⟶
      crossEquivalent RetainedTaylorEvaluationName.nameF RawCharacterGrowingWeightName.nameF
        (RetainedTaylorEvaluationName.data (var 0) (var 1) (var 2)
          (centeredVertex (var 2) (var 3) (var 4) (var 5) (var 6)))
        (rawData (var 0) (var 1) (var 5) (var 3) (var 6) (var 3*var 4) (var 3) (var 4))) := by
  apply closeUniv 7
  refine .impI ?_
  exact cross_agreement_at_vertex (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6)
    Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportVertexAgreement
