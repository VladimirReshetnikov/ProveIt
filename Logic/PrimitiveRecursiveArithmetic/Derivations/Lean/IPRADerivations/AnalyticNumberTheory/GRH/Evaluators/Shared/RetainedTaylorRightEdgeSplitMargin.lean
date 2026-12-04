import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorRightEdgeMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorSplitValueError

/-!
# Margin of the returned retained split at the literal right edge
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorRightEdgeSplitMargin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalDistanceOrder (distance_radius_mono_den)
open GaussianCoefficientNameBounds (unit)
open GaussianTaylorSplitCore (returnedPolynomial)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (source status)
open QuadraticRightBoxGrid (centeredVertex)
open QuadraticTaylorSplit (horizon splitStage)
open QuarticTaylorCoefficientProgram (anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def buffer (q ordinal J k : PTm n) : PTm n :=
  let T := entry (block q) ordinal
  returnedPolynomial (source (sndT T) q (fstT T) J (succ k)) (horizon q J (succ k)) (splitStage q J k)

def value (q ordinal J k S H j : PTm n) : PTm n :=
  evaluate (buffer q ordinal J k) (centeredVertex J S H (num 4*S) j)

/-- The report's exact inner disk bound implies the radius needed to pay
the error of the returned split. -/
theorem vertex_radius (q ordinal J S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hleft : Γ ⊢[PRAAx] le S (num 32*i))
    (hright : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) :
    Γ ⊢[PRAAx] bounded (centeredVertex J S H i j) (succ (anchor J)) one := by
  have hsrc := ChangedLevelTaylorPrimeVertex.taylor_source_at_vertex q ordinal J S H i j
    hq ho hS hleft hright hj hJ
  have h128 : Γ ⊢[PRAAx] le one (num 128) := Common.one_le_succ (num 127)
  have hcap : Γ ⊢[PRAAx] le (RetainedTaylorDegreeBudget.innerNumerator J*one)
      (succ (anchor J)*num 128) := by
    have e : Γ ⊢[PRAAx] RetainedTaylorDegreeBudget.blockSize J ≐ num 128*anchor J :=
      congrMul (pw_numeral 2 7) (.eqRefl _)
    exact le_trans (le_congr (Common.mul_one_right _).eqSymm e
      (GaussianRationalMonicReconstruction.monus_le_left _ _))
      (le_congr (.eqRefl _) (by ipra_ring) (le_add_right _ (num 128)))
  exact GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _
    h128 (le_refl one) hcap hsrc.andE₂.andE₂.andE₂

/-- A one-quarter margin of the original stored value gives a one-eighth
margin of the actual returned split at the same centered query. -/
theorem lower_of_stored (q ordinal J k w : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hk : Γ ⊢[PRAAx] le (num 3) (succ k))
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hz : Γ ⊢[PRAAx] bounded w (succ (anchor J)) one)
    (hbase : Γ ⊢[PRAAx] lower (entry (GeneratedVertexNormSamples.values q J (succ k) w) (succ ordinal))
      one (num 4)) :
    Γ ⊢[PRAAx] lower (evaluate (buffer q ordinal J k) w) one (num 8) := by
  let A := entry (GeneratedVertexNormSamples.values q J (succ k) w) (succ ordinal)
  let B := evaluate (buffer q ordinal J k) w
  have E := RetainedTaylorSplitValueError.scheduled_error q ordinal J k w (Common.pos_of_one_le hq) ho hs hz
  have hdist : Γ ⊢[PRAAx] distanceBounded A B one (unit (succ k)) :=
    GaussianRationalDistanceOrder.distance_congr
      (GeneratedVertexNormSamples.values_succ q J (succ k) w ordinal ho).eqSymm
      (.eqRefl B) (.eqRefl _) (.eqRefl _) E
  have h8 : Γ ⊢[PRAAx] le one (num 8) := Common.one_le_succ (num 7)
  have hpay : Γ ⊢[PRAAx] le (num 8) (unit (succ k)) :=
    le_congr (pw_numeral 2 3) (.eqRefl _) (GaussianExponentialReference.unit_monotone hk)
  have err := distance_radius_mono_den h8 hpay hdist
  have h4 : Γ ⊢[PRAAx] le one (num 4) := Common.one_le_succ (num 3)
  exact lower_congr (.eqRefl _) (.eqRefl _) (by ipra_ring)
    (GaussianRationalWeightedApartness.lower_after_relative_error A B one (num 4) one h4
      (le_refl one) hbase (GaussianRationalDistanceOrder.distance_congr (.eqRefl _) (.eqRefl _)
        (one_mul one).eqSymm (by ipra_ring) err))

/-- The actual returned split polynomial is bounded below by one eighth
at every literal right-edge vertex of the report at stages k ≥ 549. -/
theorem split_lower (q ordinal J k S H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 549) k)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one) :
    Γ ⊢[PRAAx] lower (value q ordinal J k S H j) one (num 8) := by
  let r : PTm n := num 7
  let w := centeredVertex J S H (num 4*S) j
  have hstage : Γ ⊢[PRAAx] le (num 550) (succ k) := Common.succ_le_succ hk
  have hlate : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock r) (succ k) := by
    exact le_congr (by dsimp only [RetainedTaylorEvaluationName.clock,r]; ipra_ring) (.eqRefl _) hstage
  have base := RetainedTaylorRightEdgeMargin.stored_lower r q ordinal J (succ k) S H j
    hq ho hS hj hJ (le_refl _) hlate
  have hprecision : Γ ⊢[PRAAx] le (num 3) (succ k) :=
    le_trans (le_of_eq_add (d := num 547) (by ipra_ring)) hstage
  have left : Γ ⊢[PRAAx] le S (num 32*(num 4*S)) :=
    le_of_eq_add (d := num 127*S) (by ipra_ring)
  exact lower_of_stored q ordinal J k w hq ho hprecision hs
    (vertex_radius q ordinal J S H (num 4*S) j hq ho hS left (le_refl _) hj hJ) base

/-- Read the returned polynomial at any centered query as the exact
leading coefficient times the full returned root product. -/
theorem root_product_at (q ordinal J k w : PTm n)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one) :
    let T := entry (block q) ordinal
    let R := NonprincipalExponentTaylorSplit.roots (sndT T) q (fstT T) J k
    Γ ⊢[PRAAx] evaluate (buffer q ordinal J k) w ≐
      GaussianRationalHorner.qmul (NonprincipalExponentTaylorSplit.leading (sndT T) q (fstT T) J k)
        (GaussianRationalReconstruction.product R (length R) w) := by
  let T := entry (block q) ordinal
  let C := source (sndT T) q (fstT T) J (succ k)
  let B := horizon q J (succ k)
  let t := splitStage q J k
  let R := NonprincipalExponentTaylorSplit.roots (sndT T) q (fstT T) J k
  let d := GaussianTaylorSplitCore.degree C B
  have htag : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status C B ≐ one :=
    (GaussianTaylorSplitCore.returned_status C B t).eqSymm.eqTrans hs
  have hlen : Γ ⊢[PRAAx] length R ≐ d :=
    GaussianTaylorSplitCore.root_count C B t htag
  have e : Γ ⊢[PRAAx] GaussianRationalReconstruction.product R d w ≐
      GaussianRationalReconstruction.product R (length R) w := by
    ipra_congr (GaussianRationalReconstruction.product (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl R,hlen.eqSymm,.eqRefl w]
  exact (GaussianTaylorSplitCore.returned_product_evaluation C B t w htag).eqTrans
    (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) e)

/-- The same margin holds for the lead times the actual centered root fold,
including every listed occurrence. -/
theorem root_product_lower (q ordinal J k S H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 549) k)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one) :
    let T := entry (block q) ordinal
    let w := centeredVertex J S H (num 4*S) j
    let R := NonprincipalExponentTaylorSplit.roots (sndT T) q (fstT T) J k
    Γ ⊢[PRAAx] lower (GaussianRationalHorner.qmul (NonprincipalExponentTaylorSplit.leading (sndT T) q (fstT T) J k)
      (GaussianRationalReconstruction.product R (length R) w)) one (num 8) := by
  exact lower_congr (root_product_at q ordinal J k (centeredVertex J S H (num 4*S) j) hs)
    (.eqRefl _) (.eqRefl _) (split_lower q ordinal J k S H j hq ho hS hj hJ hk hs)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorRightEdgeSplitMargin
