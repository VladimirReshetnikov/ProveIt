import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightReturnedEulerQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedRightPerronSeparation

/-! The successful nonprincipal Taylor split supplies the original right contour comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightReturnedEulerFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalSumSegments (segment)
open GaussianRationalMetric (distanceBounded)
open GeneratedExponentTables (block count subst_block subst_count)
open NonprincipalExponentTaylorSplit (roots status subst_status)
open RetainedRightContourEulerRows (signedEulerValue signedEulerWindow splitEulerDistance signed_euler_window_error)
open RetainedRightContourIntegration (quotientSample)
open RetainedRightContourRootSum (perRootFold queryRows retained_right_height rowCount weightRows)
open RetainedRightContourValueTransfer (valueClock)
open RetainedRightPerronSeparation (euler_window_prime_power_fold primePowerPerronFold)
open RetainedRightReturnedEulerQuotient (comparisonStage subst_comparisonStage original_split_floor returned_quotient_euler_dyadic)
open RetainedRightScheduledEulerQuotient (observationPrecision subst_observationPrecision)
open RetainedRightTaylorDerivativeName (source)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem split_euler_distance_of_returned (r q o J k S H : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hs : let T := entry (block q) o
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hk : Γ ⊢[PRAAx] le (comparisonStage r q J) (succ k)) :
    Γ ⊢[PRAAx] splitEulerDistance (observationPrecision (succ r) q J) q o J k S H r := by
  refine .allI (.impI ?_)
  let sh (x : PTm n) := Syn.shift x
  let j : PTm (n+1) := var 0
  let Δ := lt j (rowCount (sh S) (sh H)) :: Γ.map Fm.shift
  let T := entry (block (sh q)) (sh o)
  have hos : Δ ⊢[PRAAx] lt (sh o) (count (sh q)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_lt,subst_count] using ho.shift.wk
  have hHs : Δ ⊢[PRAAx] le (sh H) (sh J+num 8) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_add,PTm.subst_num] using hH.shift.wk
  have hsrc : Δ ⊢[PRAAx] source (sh q) (sh o) (sh J) (sh S) (sh H) j :=
    .andI (.andI (Order.shift_one_le hq).wk hos)
      (.andI (Order.shift_one_le hS).wk (.andI Prf.hyp0 hHs))
  have hss : Δ ⊢[PRAAx] status (sndT T) (sh q) (fstT T) (sh J) (sh k) ≐ one := by
    simpa only [Δ,T,sh,Fm.shift,Syn.shift,Fm.subst_eq,subst_status,subst_block,subst_entry,
      subst_fstT,subst_sndT,one,PTm.subst_succ,PTm.subst_zero] using hs.shift.wk
  have hks : Δ ⊢[PRAAx] le (comparisonStage (sh r) (sh q) (sh J)) (succ (sh k)) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_comparisonStage,PTm.subst_succ] using hk.shift.wk
  have compare := returned_quotient_euler_dyadic
    (sh r) (sh q) (sh o) (sh J) (sh k) (sh S) (sh H) j hsrc hss hks
  simpa only [Δ,j,sh,splitEulerDistance,Syn.shift,subst_observationPrecision,PTm.subst_succ,
    signedEulerValue,RetainedRightNamedEulerDerivative.eulerVertex] using compare.andE₂

/-- The comparison uses one Euler precision and one split stage floor for the
entire selected right window. -/
theorem returned_euler_window_error (v p y h q o J k S H U : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hU : Γ ⊢[PRAAx] le U (S*H))
    (hs : let T := entry (block q) o
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hk : Γ ⊢[PRAAx] le (comparisonStage (valueClock v y h H) q J) (succ k)) :
    let s := observationPrecision (succ (valueClock v y h H)) q J
    Γ ⊢[PRAAx] distanceBounded (quotientSample p y h q o J k S H U)
      (signedEulerWindow p s y h q o S H U) one (unit v) := by
  intro s
  let r := valueClock v y h H
  exact signed_euler_window_error v r p s y h q o J k S H U hy hh hS hU (le_refl r)
    (split_euler_distance_of_returned r q o J k S H hq ho hS hH hs hk)

/-- Each actual returned root occurrence contributes to the same weighted
right fold, with the same signed Euler error bound. -/
theorem returned_root_window_euler_error (v p y h q o J k S H U : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hU : Γ ⊢[PRAAx] le U (S*H))
    (hs : let T := entry (block q) o
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hk : Γ ⊢[PRAAx] le (comparisonStage (valueClock v y h H) q J) (succ k)) :
    let s := observationPrecision (succ (valueClock v y h H)) q J
    let T := entry (block q) o
    let a := monus (S*H) U
    let M := two*U
    let V := segment (queryRows J S H) a M
    let W := segment (weightRows p y h S H) a M
    Γ ⊢[PRAAx] distanceBounded (perRootFold (roots (sndT T) q (fstT T) J k) V W M)
      (signedEulerWindow p s y h q o S H U) one (unit v) := by
  intro s T a M V W
  have hready := original_split_floor (valueClock v y h H) q J k hk
  have root := retained_right_height p y h q o J k S H U hq ho hS hH hready hU hs
  exact distance_congr root (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (returned_euler_window_error v p y h q o J k S H U hy hh hq ho hS hH hU hs hk)

/-- Compare the literal root sum with a separately selected original
Euler stage. The stage need only pay the window precision and is
independent of the Taylor derivative comparison clock. -/
theorem returned_root_window_euler_error_at (v s p y h q o J k S H U : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hU : Γ ⊢[PRAAx] le U (S*H))
    (hs : let T := entry (block q) o
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (late : Γ ⊢[PRAAx] le (succ (succ (valueClock v y h H))) s)
    (hk : Γ ⊢[PRAAx] le (comparisonStage (succ (succ (valueClock v y h H))) q J) (succ k)) :
    let T := entry (block q) o
    let a := monus (S*H) U
    let M := two*U
    let V := segment (queryRows J S H) a M
    let W := segment (weightRows p y h S H) a M
    Γ ⊢[PRAAx] distanceBounded (perRootFold (roots (sndT T) q (fstT T) J k) V W M)
      (signedEulerWindow p s y h q o S H U) one (unit v) := by
  let r := valueClock v y h H
  let R := succ (succ r)
  let t := observationPrecision (succ R) q J
  have ht : Γ ⊢[PRAAx] le R t :=
    le_trans (le_succ_self R) (le_trans (le_add_right (succ R) (num 6)) (le_add_right _ _))
  have rows := RetainedRightContourEulerRows.split_euler_distance_retime r s t q o J k S H
    hq ho hS late ht (split_euler_distance_of_returned R q o J k S H hq ho hS hH hs hk)
  have root := retained_right_height p y h q o J k S H U hq ho hS hH
    (original_split_floor R q J k hk) hU hs
  exact distance_congr root (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (signed_euler_window_error v r p s y h q o J k S H U hy hh hS hU (le_refl r) rows)

/-- The literal sum over returned roots compares to the finite Perron
fold with the coefficients and scalar weights in their original order. -/
theorem returned_root_window_perron_error (v p y h q o J k S H U : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hU : Γ ⊢[PRAAx] le U (S*H))
    (hs : let T := entry (block q) o
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hk : Γ ⊢[PRAAx] le (comparisonStage (valueClock v y h H) q J) (succ k)) :
    let s := observationPrecision (succ (valueClock v y h H)) q J
    let T := entry (block q) o
    let a := monus (S*H) U
    let M := two*U
    let V := segment (queryRows J S H) a M
    let W := segment (weightRows p y h S H) a M
    Γ ⊢[PRAAx] distanceBounded (perRootFold (roots (sndT T) q (fstT T) J k) V W M)
      (primePowerPerronFold p s y h q o S H U) one (unit v) := by
  intro s T a M V W
  exact distance_congr (.eqRefl _) (euler_window_prime_power_fold p s y h q o S H U hU)
    (.eqRefl _) (.eqRefl _)
    (returned_root_window_euler_error v p y h q o J k S H U hy hh hq ho hS hH hU hs hk)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightReturnedEulerFold
