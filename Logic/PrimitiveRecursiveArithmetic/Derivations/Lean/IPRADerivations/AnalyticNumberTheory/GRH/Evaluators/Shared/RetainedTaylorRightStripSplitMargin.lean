import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorRightEdgeSplitMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorRightStripMargin

/-!
# Margin of the returned retained split on the original right strip
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorRightStripSplitMargin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalLowerBounds (lower lower_congr)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (status roots leading)
open QuadraticRightBoxGrid (centeredVertex)
open RetainedTaylorRightEdgeSplitMargin (buffer lower_of_stored vertex_radius root_product_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def value (q ordinal J k S H i j : PTm n) : PTm n :=
  evaluate (buffer q ordinal J k) (centeredVertex J S H i j)

/-- The actual rational split has norm at least one eighth at every
original mesh vertex of the strip with real part between 2 and 4. -/
theorem split_lower (q ordinal J k S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hleft : Γ ⊢[PRAAx] le (two*S) i)
    (hright : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one) :
    Γ ⊢[PRAAx] lower (value q ordinal J k S H i j) one (num 8) := by
  let r : PTm n := num 8
  have hstage : Γ ⊢[PRAAx] le (num 551) (succ k) := Common.succ_le_succ hk
  have hlate : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock r) (succ k) :=
    le_congr (by dsimp only [RetainedTaylorEvaluationName.clock,r]; ipra_ring) (.eqRefl _) hstage
  have base := RetainedTaylorRightStripMargin.stored_lower r q ordinal J (succ k) S H i j
    hq ho hS hleft hright hj hJ (le_refl _) hlate
  have hprecision : Γ ⊢[PRAAx] le (num 3) (succ k) :=
    le_trans (le_of_eq_add (d := num 548) (by ipra_ring)) hstage
  have left : Γ ⊢[PRAAx] le S (num 32*i) :=
    le_trans (le_trans (le_of_eq_add (d := S) (by ipra_ring)) hleft)
      (le_of_eq_add (d := num 31*i) (by ipra_ring))
  exact lower_of_stored q ordinal J k (centeredVertex J S H i j) hq ho hprecision hs
    (vertex_radius q ordinal J S H i j hq ho hS left hright hj hJ) base

/-- The same margin holds for the literal lead times the entire list of
returned centered root factors, counted with their multiplicities. -/
theorem root_product_lower (q ordinal J k S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hleft : Γ ⊢[PRAAx] le (two*S) i)
    (hright : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one) :
    let T := entry (block q) ordinal
    let w := centeredVertex J S H i j
    let R := roots (sndT T) q (fstT T) J k
    Γ ⊢[PRAAx] lower (qmul (leading (sndT T) q (fstT T) J k)
      (GaussianRationalReconstruction.product R (length R) w)) one (num 8) :=
  lower_congr (root_product_at q ordinal J k (centeredVertex J S H i j) hs) (.eqRefl _) (.eqRefl _)
    (split_lower q ordinal J k S H i j hq ho hS hleft hright hj hJ hk hs)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorRightStripSplitMargin
