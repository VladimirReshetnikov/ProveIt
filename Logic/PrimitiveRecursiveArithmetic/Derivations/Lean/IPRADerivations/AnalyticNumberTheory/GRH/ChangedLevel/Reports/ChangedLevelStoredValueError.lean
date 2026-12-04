import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelStoredEulerCorrection
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelScheduledQuotientError

/-! # Compare the original stored values and original stored correction -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelStoredValueError

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalHorner (qzero qmul canonical canonical_congr)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_radius_mono_den)
open ChangedLevelTaylorPrimeVertex (taylorF data taylor_source_at_vertex)
open ChangedLevelStoredEulerCorrection (stored)
open GeneratedExponentTables (count)
open GeneratedVertexNormSamples (values values_succ)
open QuadraticRightBoxGrid (centeredVertex)
open ChangedLevelExponentPacket (changedIndex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sourceCap (q ordinal J S H i j : PTm n) : PTm n := one+GaussianNameBounds.U taylorF (data q ordinal J S H i j)

def cost (q Q ordinal J S H i j : PTm n) : PTm n :=
  ChangedLevelScheduledQuotientError.cost q Q ordinal J S H i j+
    sourceCap q ordinal J S H i j*ChangedLevelStoredEulerCorrection.cost Q

private theorem source_bound (r q ordinal J k S H i j : PTm n)
    (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hx : Γ ⊢[PRAAx] RetainedTaylorEvaluationName.source q ordinal J (centeredVertex J S H i j))
    (hk : Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock r) k) :
    Γ ⊢[PRAAx] bounded (entry (values q J k (centeredVertex J S H i j)) (succ ordinal))
      (sourceCap q ordinal J S H i j) one := by
  let z := centeredVertex J S H i j
  let x := data q ordinal J S H i j
  let N := ap2 taylorF r x
  let A := entry (values q J k z) (succ ordinal)
  have readA := values_succ q J k z ordinal ho
  have readN := RetainedTaylorEvaluationName.sample_at (Γ := Γ) r q ordinal J z
  have canA : Γ ⊢[PRAAx] canonical A := canonical_congr readA (RetainedTaylorEvaluationName.scheduled_canonical q ordinal J k z)
  have canN : Γ ⊢[PRAAx] canonical N := RetainedTaylorEvaluationName.name_canonical r q ordinal J z
  have b := GaussianNameBounds.sample_bound taylorF x r (RetainedTaylorEvaluationName.name_pointCN q ordinal J z hx)
  have b₀ := bound_congr (qsub_zero_right N canN).eqSymm (.eqRefl _) (.eqRefl _) b
  have close := distance_congr readA.eqSymm readN.eqSymm (.eqRefl _) (.eqRefl _)
    (RetainedTaylorEvaluationName.later_observation r k q ordinal J z hx hk)
  have e := distance_triangle_same A N qzero _ _ _ (le_refl one)
    (distance_radius_mono_den (le_refl one) (unit_positive r) close) b₀
  exact bound_congr (qsub_zero_right A canA) (.eqRefl _) (.eqRefl _) e

/-- Compare the literal inflated value to the stored divisor value
multiplied by the literal unit-capped report correction. -/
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
      (qmul (entry (values q J k (centeredVertex J S H i j)) (succ ordinal)) (stored r q Q ordinal S H i j))
      (cost q Q ordinal J S H i j) (unit r) := by
  have left : Γ ⊢[PRAAx] le S (num 32*i) := le_trans hleft
    (mul_le_mul_right i (le_congr (.eqRefl _) (by ipra_ring) (le_add_right (num 8) (num 24))))
  have hsrc := taylor_source_at_vertex q ordinal J S H i j hq ho hS left hright hj hJ
  have bound := source_bound r q ordinal J k S H i j ho hsrc hk
  have valueError := ChangedLevelScheduledQuotientError.stored_quotient_error r q Q ordinal J K k l S H i j
    hq hQ hd ho hS left hright hj hJ hK hk hl
  have correctionError := ChangedLevelStoredEulerCorrection.name_against_stored r q Q ordinal S H i j
    hq hd ho hS hleft hright hj hr
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive r) valueError
    (distance_mul_left_one (unit_positive r) bound correctionError)

theorem stored_error_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 12
    ((le one (var 1) ⋏ le one (var 2) ⋏ dvd (var 1) (var 2) ⋏ lt (var 3) (count (var 1)) ⋏
      le one (var 8) ⋏ le (var 8) (num 8*var 10) ⋏ le (var 10) (num 4*var 8) ⋏
      le (var 11) (two*(var 8*var 9)) ⋏ le (var 9) (var 4+num 8) ⋏ le (var 9) (var 5+num 8) ⋏
      le (num 23) (var 0) ⋏ le (RetainedTaylorEvaluationName.clock (var 0)) (var 6) ⋏
      le (RetainedTaylorEvaluationName.clock (var 0)) (var 7)) ⟶
    distanceBounded
      (entry (values (var 2) (var 5) (var 7) (centeredVertex (var 5) (var 8) (var 9) (var 10) (var 11)))
        (succ (changedIndex (var 1) (var 2) (var 3))))
      (qmul (entry (values (var 1) (var 4) (var 6) (centeredVertex (var 4) (var 8) (var 9) (var 10) (var 11)))
        (succ (var 3))) (stored (var 0) (var 1) (var 2) (var 3) (var 8) (var 9) (var 10) (var 11)))
      (cost (var 1) (var 2) (var 3) (var 4) (var 8) (var 9) (var 10) (var 11)) (unit (var 0))) := by
  apply closeUniv 12
  refine .impI ?_
  exact stored_error (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9)
    (var 10) (var 11)
    Prf.hyp0.andE₁
    Prf.hyp0.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChangedLevelStoredValueError
