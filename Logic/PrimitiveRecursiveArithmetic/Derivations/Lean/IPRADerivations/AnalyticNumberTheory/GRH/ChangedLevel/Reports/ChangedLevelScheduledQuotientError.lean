import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelScheduledPrimeError
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelTaylorQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorUniformValueBound

/-!
# Stored Taylor values at the endpoints of a full quotient

At the actual shared report vertex, the quotient factor name gives
the same dyadic transfer as the prime-step comparison. It uses the
uniform radius of the full correction name.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelScheduledQuotientError

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalHorner (qmul)
open GeneratedExponentTables (count)
open GeneratedVertexNormSamples (values)
open ChangedLevelExponentPacket (changedIndex)
open ChangedLevelExponentPacketValidity (changedIndex_live)
open ChangedLevelTaylorPrimeVertex (data taylor_source_at_vertex)
open ChangedLevelTaylorQuotient (correctionData quotient_at_vertex)
open ChangedLevelScheduledPrimeError (storedCost stored_error_of_cross storedCostWithCap stored_error_of_cross_with_cap)
open QuadraticRightBoxGrid (centeredVertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def cost (q Q ordinal J S H i j : PTm n) : PTm n :=
  storedCost (data q ordinal J S H i j) (ChangedLevelCorrectionName.radius q (quo Q q))

/-- Compare the actual induced Taylor slot against the actual source
slot multiplied by the full regular correction sample. -/
theorem stored_quotient_error (r q Q ordinal J K k l S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hQ : Γ ⊢[PRAAx] le one Q) (hd : Γ ⊢[PRAAx] dvd q Q)
    (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (num 32*i))
    (hr : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hK : Γ ⊢[PRAAx] le H (K+num 8))
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock r) k)
    (hlater : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock r) l) :
    Γ ⊢[PRAAx] distanceBounded
      (entry (values Q K l (centeredVertex K S H i j)) (succ (changedIndex q Q ordinal)))
      (qmul (entry (values q J k (centeredVertex J S H i j)) (succ ordinal))
        (ap2 ChangedLevelCorrectionName.nameF r (correctionData q Q ordinal S H i j)))
      (cost q Q ordinal J S H i j) (unit r) := by
  let a := changedIndex q Q ordinal
  let m := quo Q q
  have ha := (changedIndex_live (Common.pos_of_one_le hq) (Common.pos_of_one_le hQ) hd ho).andE₁
  have hx := taylor_source_at_vertex q ordinal J S H i j hq ho hS hl hr hj hJ
  have hy := taylor_source_at_vertex Q a K S H i j hQ ha hS hl hr hj hK
  have hf : Γ ⊢[PRAAx] ChangedLevelCorrectionName.source q ordinal S S :=
    .andI hq (.andI ho (.andI hS hS))
  exact stored_error_of_cross ChangedLevelCorrectionName.nameF r q Q ordinal a J K k l (centeredVertex J S H i j)
    (centeredVertex K S H i j) (correctionData q Q ordinal S H i j) (ChangedLevelCorrectionName.radius q m)
    hx hy hk hlater (ChangedLevelCorrectionName.name_pointCN q m ordinal i S j (S*H) S hf)
    (ChangedLevelCorrectionName.name_bound r q m ordinal i S j (S*H) S hf)
    (quotient_at_vertex q Q ordinal J K S H i j hq hQ hd ho hS hl hr hj hJ hK)

def uniformCost (q Q J : PTm n) : PTm n :=
  storedCostWithCap (RetainedTaylorUniformValueBound.cap q J) (ChangedLevelCorrectionName.radius q (quo Q q))

/-- Compare the same stored endpoints with a uniform report-radius budget. -/
theorem uniform_stored_quotient_error (r q Q ordinal J K k l S H i j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hQ : Γ ⊢[PRAAx] le one Q) (hd : Γ ⊢[PRAAx] dvd q Q)
    (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hl : Γ ⊢[PRAAx] le S (num 32*i))
    (hr : Γ ⊢[PRAAx] le i (num 4*S)) (hj : Γ ⊢[PRAAx] le j (two*(S*H)))
    (hJ : Γ ⊢[PRAAx] le H (J+num 8)) (hK : Γ ⊢[PRAAx] le H (K+num 8))
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock r) k)
    (hlater : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock r) l) :
    Γ ⊢[PRAAx] distanceBounded
      (entry (values Q K l (centeredVertex K S H i j)) (succ (changedIndex q Q ordinal)))
      (qmul (entry (values q J k (centeredVertex J S H i j)) (succ ordinal))
        (ap2 ChangedLevelCorrectionName.nameF r (correctionData q Q ordinal S H i j)))
      (uniformCost q Q J) (unit r) := by
  let a := changedIndex q Q ordinal
  let m := quo Q q
  have ha := (changedIndex_live (Common.pos_of_one_le hq) (Common.pos_of_one_le hQ) hd ho).andE₁
  have hx := taylor_source_at_vertex q ordinal J S H i j hq ho hS hl hr hj hJ
  have hy := taylor_source_at_vertex Q a K S H i j hQ ha hS hl hr hj hK
  have hf : Γ ⊢[PRAAx] ChangedLevelCorrectionName.source q ordinal S S :=
    .andI hq (.andI ho (.andI hS hS))
  exact stored_error_of_cross_with_cap ChangedLevelCorrectionName.nameF r q Q ordinal a J K k l (centeredVertex J S H i j)
    (centeredVertex K S H i j) (correctionData q Q ordinal S H i j) (ChangedLevelCorrectionName.radius q m) (RetainedTaylorUniformValueBound.cap q J)
    hx hy hk hlater (ChangedLevelCorrectionName.name_pointCN q m ordinal i S j (S*H) S hf)
    (ChangedLevelCorrectionName.name_bound r q m ordinal i S j (S*H) S hf)
    (RetainedTaylorUniformValueBound.name_bound _ q ordinal J _ hx)
    (quotient_at_vertex q Q ordinal J K S H i j hq hQ hd ho hS hl hr hj hJ hK)


end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelScheduledQuotientError
