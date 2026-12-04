import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelStoredEulerCorrection
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelScheduledQuotientError

/-! # A mesh-independent error budget for the changed-level stored values -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelUniformStoredError

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalHorner (qmul)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalDistanceOrder (distance_triangle_same)
open ChangedLevelTaylorPrimeVertex (taylor_source_at_vertex)
open ChangedLevelStoredEulerCorrection (stored)
open GeneratedExponentTables (count)
open GeneratedVertexNormSamples (values)
open QuadraticRightBoxGrid (centeredVertex)
open ChangedLevelExponentPacket (changedIndex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cost (q Q J : PTm n) : PTm n :=
  ChangedLevelScheduledQuotientError.uniformCost q Q J+
    RetainedTaylorUniformValueBound.cap q J*ChangedLevelStoredEulerCorrection.cost Q

/-- The shifted Taylor name and the actual stored source both fit the
uniform radius. The total error numerator thus depends only on the
levels and the source center. -/
theorem stored_error (r q Q ordinal J K k l S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hQ : Γ ⊢[PRAAx] le one Q) (hd : Γ ⊢[PRAAx] dvd q Q)
    (ho : Γ ⊢[PRAAx] lt ordinal (count q)) (hS : Γ ⊢[PRAAx] le one S)
    (hleft : Γ ⊢[PRAAx] le S (num 8*i)) (hright : Γ ⊢[PRAAx] le i (num 4*S))
    (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hK : Γ ⊢[PRAAx] le H (K+num 8))
    (hr : Γ ⊢[PRAAx] le (num 23) r)
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock r) k)
    (hl : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock r) l) :
    Γ ⊢[PRAAx] distanceBounded
      (entry (values Q K l (centeredVertex K S H i j)) (succ (changedIndex q Q ordinal)))
      (qmul (entry (values q J k (centeredVertex J S H i j)) (succ ordinal))
        (stored r q Q ordinal S H i j))
      (cost q Q J) (unit r) := by
  have left : Γ ⊢[PRAAx] le S (num 32*i) := le_trans hleft
    (mul_le_mul_right i (le_congr (.eqRefl _) (by ipra_ring) (le_add_right (num 8) (num 24))))
  have hsrc := taylor_source_at_vertex q ordinal J S H i j hq ho hS left hright hj hJ
  have bound := RetainedTaylorUniformValueBound.stored_bound q ordinal J k (centeredVertex J S H i j) hsrc
  have valueError := ChangedLevelScheduledQuotientError.uniform_stored_quotient_error r q Q ordinal J K k l S H i j
    hq hQ hd ho hS left hright hj hJ hK hk hl
  have correctionError := ChangedLevelStoredEulerCorrection.name_against_stored r q Q ordinal S H i j
    hq hd ho hS hleft hright hj hr
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive r) valueError
    (distance_mul_left_one (unit_positive r) bound correctionError)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelUniformStoredError
