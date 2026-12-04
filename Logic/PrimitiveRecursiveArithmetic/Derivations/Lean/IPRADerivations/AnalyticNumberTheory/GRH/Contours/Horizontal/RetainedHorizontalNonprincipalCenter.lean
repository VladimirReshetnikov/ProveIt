import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorRightStripSplitMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalChartProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalChartCoordinates

/-! # Nonprincipal lower bound at each original signed horizontal center -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 2500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalNonprincipalCenter

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GeneratedExponentTables (block count)
open GeneratedVertexNormSamples (values_succ)
open GaussianRationalHorner (evaluate qzero)
open GaussianRationalLowerBounds (lower lower_congr norm_positive)
open GaussianRationalRootLogDerivative (nonzero_of_norm_positive)
open GaussianRationalTranslation (evaluate_congr)
open GaussianTaylorSplitCore (failure_evaluation returned_status status_cases)
open NonprincipalExponentTaylorSplit (source source_length status)
open QuadraticRightBoxGrid (centeredVertex)
open QuadraticTaylorSplit (horizon splitStage)
open RetainedHorizontalChartCoordinates (bin_at_center)
open RetainedHorizontalChartProduct (splitChart binSplitChart bin_split_chart_value)
open RetainedHorizontalContourGeometry (top_centered bottom_centered)
open RetainedHorizontalCostDiskMask (center)
open RetainedHorizontalWideChart (binCenter)
open RetainedTaylorRightEdgeSplitMargin (buffer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def centerRow (J j : PTm n) (top : Bool) : PTm n :=
  let H := J+num 8
  let U := two*j+one
  if top then two*H+U else monus (two*H) U

private theorem center_geometry (J j : PTm n) (top : Bool) (hj : Γ ⊢[PRAAx] le j J) :
    let H := J+num 8
    let r := centerRow J j top
    Γ ⊢[PRAAx] le r (two*(two*H)) ⋏ (binCenter J j top ≐ centeredVertex J two H (num 4) r) := by
  intro H r
  let U := two*j+one
  have hU : Γ ⊢[PRAAx] le U (two*H) := by
    dsimp only [U,H]
    ipra_le 2*sl hj + 15*sl (zero_le one)
  have htop : Γ ⊢[PRAAx] le (two*H+U) (two*(two*H)) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left (two*H) hU)
  have hbot : Γ ⊢[PRAAx] le (monus (two*H) U) (two*(two*H)) :=
    le_trans (Common.monus_le_self _ _)
      (le_of_eq_add (d := two*H) (by ipra_ring))
  cases top
  · exact .andI hbot (bottom_centered J (num 4) two H U Common.one_le_two hU)
  · exact .andI htop (top_centered J (num 4) two H U Common.one_le_two)

/-- The original stored nonprincipal Taylor value has norm at least
one quarter at either center once its report stage is at least 550. -/
theorem source_bin_center_lower (q ordinal J j k : PTm n) (top : Bool)
    (hj : Γ ⊢[PRAAx] le j J)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) :
    let A := entry (block q) ordinal
    Γ ⊢[PRAAx] lower (evaluate (source (sndT A) q (fstT A) J (succ k)) (binCenter J j top)) one (num 4) := by
  intro A
  let H := J+num 8
  let r := centerRow J j top
  let z := centeredVertex J two H (num 4) r
  have geom := center_geometry J j top hj
  have hLate : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (num 8)) (succ k) :=
    le_congr (by unfold RetainedTaylorEvaluationName.clock; ipra_ring) (.eqRefl _)
      (Common.succ_le_succ hk)
  have hLow := RetainedTaylorRightStripMargin.stored_lower (num 8) q ordinal J (succ k) two H (num 4) r
    hq ho Common.one_le_two (le_congr (by ipra_ring) (.eqRefl _) (le_refl (num 4)))
    (le_of_eq_add (d := num 4) (by ipra_ring)) geom.andE₁ (le_refl H) (le_refl _) hLate
  have reading := (values_succ q J (succ k) z ordinal ho).eqTrans
    (evaluate_congr (.eqRefl (source (sndT A) q (fstT A) J (succ k))) geom.andE₂.eqSymm)
  exact lower_congr reading (.eqRefl _) (.eqRefl _) hLow

theorem source_center_lower (q ordinal J k : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) :
    let A := entry (block q) ordinal
    Γ ⊢[PRAAx] lower (evaluate (source (sndT A) q (fstT A) J (succ k)) (center J top)) one (num 4) :=
  source_bin_center_lower q ordinal J J k top (le_refl J) hq ho hk

/-- The actual split succeeds for every generated nonprincipal factor
at the same stage needed for its right-strip margin. -/
theorem split_success (q ordinal J k : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) :
    let A := entry (block q) ordinal
    Γ ⊢[PRAAx] status (sndT A) q (fstT A) J k ≐ one := by
  intro A
  let S := source (sndT A) q (fstT A) J (succ k)
  let B := horizon q J (succ k)
  let z := center J true
  have low := source_center_lower q ordinal J k true hq ho hk
  have positive := norm_positive (evaluate S z) one (num 4) (le_refl one) (Common.one_le_succ (num 3)) low
  have nonzero := nonzero_of_norm_positive _ positive
  have good : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status S B ≐ one := by
    refine (status_cases S B).orE ?_ Prf.hyp0
    exact .botE _ (.impE nonzero.wk (failure_evaluation S B z
      (source_length (sndT A) q (fstT A) J (succ k)).wk Prf.hyp0))
  exact (returned_status S B (splitStage q J k)).eqTrans good

/-- The returned polynomial has the required one-eighth lower bound at
each original physical center, expressed in its centered coordinates. -/
theorem split_bin_center_lower (q ordinal J j k : PTm n) (top : Bool)
    (hj : Γ ⊢[PRAAx] le j J)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) :
    Γ ⊢[PRAAx] lower (evaluate (buffer q ordinal J k) (binCenter J j top)) one (num 8) := by
  let H := J+num 8
  let r := centerRow J j top
  have geom := center_geometry J j top hj
  have hm := RetainedTaylorRightStripSplitMargin.split_lower q ordinal J k two H (num 4) r
    hq ho Common.one_le_two (le_congr (by ipra_ring) (.eqRefl _) (le_refl (num 4)))
    (le_of_eq_add (d := num 4) (by ipra_ring)) geom.andE₁ (le_refl H) hk
    (split_success q ordinal J k hq ho hk)
  exact lower_congr (evaluate_congr (.eqRefl (buffer q ordinal J k)) geom.andE₂.eqSymm)
    (.eqRefl _) (.eqRefl _) hm

theorem split_center_lower (q ordinal J k : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) :
    Γ ⊢[PRAAx] lower (evaluate (buffer q ordinal J k) (center J top)) one (num 8) :=
  split_bin_center_lower q ordinal J J k top (le_refl J) hq ho hk

/-- The same margin at zero on the actual affine 63/32 chart. -/
theorem bin_center_lower (q ordinal J j k : PTm n) (top : Bool)
    (hj : Γ ⊢[PRAAx] le j J)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) :
    let A := entry (block q) ordinal
    let S := source (sndT A) q (fstT A) J (succ k)
    let B := horizon q J (succ k)
    let T := splitStage q J k
    Γ ⊢[PRAAx] lower (evaluate (binSplitChart S B T J j top) qzero) one (num 8) := by
  intro A S B T
  have hs : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status S B ≐ one :=
    (returned_status S B T).eqSymm.eqTrans (split_success q ordinal J k hq ho hk)
  have e := (bin_split_chart_value S B T J j qzero top hs).eqTrans
    (evaluate_congr (.eqRefl _) (bin_at_center J j top))
  exact lower_congr e.eqSymm (.eqRefl _) (.eqRefl _) (split_bin_center_lower q ordinal J j k top hj hq ho hk)

theorem center_lower (q ordinal J k : PTm n) (top : Bool)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 550) k) :
    let A := entry (block q) ordinal
    let S := source (sndT A) q (fstT A) J (succ k)
    let B := horizon q J (succ k)
    let T := splitStage q J k
    Γ ⊢[PRAAx] lower (evaluate (splitChart S B T J top) qzero) one (num 8) :=
  bin_center_lower q ordinal J J k top (le_refl J) hq ho hk

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalNonprincipalCenter
