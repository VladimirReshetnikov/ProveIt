import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorCommonSampling
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticDyadicTail
import IPRADerivations.Core.Division
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RetainedTaylorSharedCutoffTail

/-! # Compare the literal Taylor schedule with an exponentially shorter Dirichlet fold -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorPrunedSampling

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GeneratedExponentTables (block count)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (termCountFor termCountFor_positive coefficientPrecisionFor strictBinaryLength)
open NonprincipalTaylorCoefficientProgram (cutoff)
open NonprincipalExponentTaylorTable (scheduledTable)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono distance_triangle_same)
open GaussianRationalFiniteSum (sum sum_index_congr)
open GaussianRationalFubini (rowSumBody)
open RetainedTaylorFiniteExponential (cell)
open RetainedTaylorCommonSampling (exponentialData rootClock logClock errorCost scheduled_common_sampling)
open RetainedTaylorSharedCutoffTail (shared_cutoff_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The shorter cutoff pays the term count by adding its bit length to the
requested precision. The degree and both common observation clocks are retained. -/
def prunedCutoff (q J k v : PTm n) : PTm n :=
  q*unit (v+binaryLength (termCountFor q J k))

private theorem length_fits_schedule (q J k v : PTm n)
    (hk : Γ ⊢[PRAAx] le (phasePrecisionFloor v) k) :
    Γ ⊢[PRAAx] le (v+binaryLength (termCountFor q J k)) (coefficientPrecisionFor q J k) := by
  let M := termCountFor q J k
  let W := succ M*pw (succ (anchor J)) M
  let B := strictBinaryLength W
  have wb : Γ ⊢[PRAAx] le W (unit B) :=
    le_trans (le_trans (Common.le_add_monus W one) (add_le_add_right _ Common.one_le_two))
      (binary_length_correct _).andE₁
  have mw : Γ ⊢[PRAAx] le M W :=
    le_trans (le_succ_self _) (le_congr (Common.mul_one_right _) (.eqRefl _)
      (mul_le_mul_left (succ M) (GaussianFactorBudget.power_positive _ _ (Common.one_le_succ _))))
  have leB : Γ ⊢[PRAAx] le (binaryLength M) B := by
    refine .orE (lt_or_le B (binaryLength M)) ?_ Prf.hyp0
    exact .botE _ (.impE (binary_length_minimal M B Prf.hyp0) (le_trans mw wb).wk)
  exact add_le_add₂ (le_trans (le_add_right v (num 526)) (le_trans hk (le_succ_self k))) leB

/-- Any shorter cutoff can be used if it pays the original degree
count at the requested dyadic scale. The raw evaluator may impose its
own period alignment on this cutoff. -/
theorem scheduled_short_cutoff_sampling (q b J k v z H : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hk : Γ ⊢[PRAAx] le (phasePrecisionFloor v) k) (hz : Γ ⊢[PRAAx] bounded z one one)
    (hH : Γ ⊢[PRAAx] le one H)
    (hHN : Γ ⊢[PRAAx] le H (cutoff q J (coefficientPrecisionFor q J k)))
    (pay : Γ ⊢[PRAAx] le (termCountFor q J k*unit v) H) :
    let M := termCountFor q J k
    let T := entry (block q) b
    Γ ⊢[PRAAx] distanceBounded
      (sum (rowSumBody cell) H (pairT M (exponentialData q b J k z)))
      (evaluate (scheduledTable (sndT T) q (fstT T) J k) z) (pw (num 3) (num 8)+errorCost) (unit v) := by
  let s := coefficientPrecisionFor q J k
  let N := cutoff q J s
  let M := termCountFor q J k
  let L := monus N H
  let x := exponentialData q b J k z
  let R : PTm n := pw (num 3) (num 8)
  let body := rowSumBody cell
  have e : Γ ⊢[PRAAx] N ≐ H+L := eq_add_of_le hHN
  have hm : Γ ⊢[PRAAx] M ≐ succ (pred M) :=
    Common.pos_of_one_le (termCountFor_positive q J k)
  have left : Γ ⊢[PRAAx] sum body (H+L) (pairT (succ (pred M)) x) ≐ sum body N (pairT M x) :=
    GaussianRationalFiniteSum.sum_index_congr body e.eqSymm (congrPairT hm.eqSymm (.eqRefl _))
  have right : Γ ⊢[PRAAx] sum body H (pairT (succ (pred M)) x) ≐ sum body H (pairT M x) :=
    GaussianRationalFiniteSum.sum_index_congr body (.eqRefl H) (congrPairT hm.eqSymm (.eqRefl _))
  have err : Γ ⊢[PRAAx] distanceBounded (sum body N (pairT M x)) (sum body H (pairT M x)) (M*R) H :=
    distance_congr left right (congrMul hm.eqSymm (.eqRefl R)) (.eqRefl H)
      (shared_cutoff_distance q b J (rootClock q J k) (logClock q J k) z H L (pred M) hq hb hH hz)
  have budget : Γ ⊢[PRAAx] le ((M*R)*unit v) (R*H) :=
    le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left R pay)
  have d := unit_positive (Γ := Γ) v
  exact distance_triangle_same _ _ _ _ _ _ d
    (distance_symmetric _ _ _ _ d (distance_radius_mono _ _ _ _ _ _ hH d budget err))
    (scheduled_common_sampling q b J k v z hq hb hk hz)

/-- Compare the original varying-degree Taylor schedule directly to the
shortened exponential fold, with the same explicit dyadic scale. -/
theorem scheduled_pruned_sampling (q b J k v z : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hk : Γ ⊢[PRAAx] le (phasePrecisionFloor v) k) (hz : Γ ⊢[PRAAx] bounded z one one) :
    let M := termCountFor q J k
    let T := entry (block q) b
    Γ ⊢[PRAAx] distanceBounded
      (sum (rowSumBody cell) (prunedCutoff q J k v) (pairT M (exponentialData q b J k z)))
      (evaluate (scheduledTable (sndT T) q (fstT T) J k) z) (pw (num 3) (num 8)+errorCost) (unit v) := by
  let s := coefficientPrecisionFor q J k
  let N := cutoff q J s
  let M := termCountFor q J k
  let H := prunedCutoff q J k v
  let ℓ := binaryLength M
  have qw : Γ ⊢[PRAAx] le one q := Common.one_le_of_pos hq
  have hH : Γ ⊢[PRAAx] le one H := Common.one_le_mul _ _ qw (unit_positive (v+ℓ))
  have hpow : Γ ⊢[PRAAx] le (unit (v+ℓ)) (unit (succ s)) :=
    pw_le_pw_exp Common.one_le_two (le_trans (length_fits_schedule q J k v hk) (le_succ_self s))
  have hHN : Γ ⊢[PRAAx] le H N := mul_le_mul_left q
    (le_trans hpow (le_congr (one_mul _) (.eqRefl _)
      (mul_le_mul_right (unit (succ s)) (le_add_left one (anchor J)))))
  have pay : Γ ⊢[PRAAx] le (M*unit v) H := by
    have o := mul_le_mul_left (unit v) (binary_length_correct (Γ := Γ) M).andE₁
    have r := le_congr (mul_comm _ _) (pw_add two v ℓ).eqSymm o
    exact le_trans r (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit (v+ℓ)) qw))
  exact scheduled_short_cutoff_sampling q b J k v z H hq hb hk hz hH hHN pay

open ComplexQuarticDyadicTail (dyadic)

/-- Round the required binary cutoff exponent up to an even integer so it
is also one of the raw evaluator's geometric stages. -/
def alignedIndex (q J k v : PTm n) : PTm n :=
  quo (succ (v+binaryLength (termCountFor q J k))) two

private theorem double_aligned_index (q J k v : PTm n) :
    let u := v+binaryLength (termCountFor q J k)
    let t := alignedIndex q J k v
    Γ ⊢[PRAAx] le u (two*t) ⋏ le (two*t) (succ u) := by
  let u := v+binaryLength (termCountFor q J k)
  let t := alignedIndex q J k v
  let r := rem (succ u) two
  have e : Γ ⊢[PRAAx] succ u ≐ two*t+r ⋏ lt r two := LeanProofs.IPRA.div_mod (succ u) one
  have hr : Γ ⊢[PRAAx] le r one := Common.le_of_lt_succ e.andE₂
  have hl : Γ ⊢[PRAAx] le (succ u) (succ (two*t)) :=
    le_congr e.andE₁.eqSymm (succ_eq_add_one (two*t)).eqSymm (add_le_add_left (two*t) hr)
  exact .andI ((succ_monus_succ _ _).eqSymm.eqTrans hl)
    (le_congr (.eqRefl _) e.andE₁.eqSymm (le_add_right (two*t) r))

/-- The original Taylor schedule is close to a shortened exponential fold
whose cutoff is literally a member of the original raw geometric schedule. -/
theorem scheduled_geometric_sampling (q b J k v z : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hk : Γ ⊢[PRAAx] le (phasePrecisionFloor v) k) (hz : Γ ⊢[PRAAx] bounded z one one) :
    let M := termCountFor q J k
    let T := entry (block q) b
    let H := q*dyadic (alignedIndex q J k v)
    Γ ⊢[PRAAx] distanceBounded
      (sum (rowSumBody cell) H (pairT M (exponentialData q b J k z)))
      (evaluate (scheduledTable (sndT T) q (fstT T) J k) z) (pw (num 3) (num 8)+errorCost) (unit v) := by
  let s := coefficientPrecisionFor q J k
  let M := termCountFor q J k
  let ℓ := binaryLength M
  let t := alignedIndex q J k v
  let u := v+ℓ
  let H := q*dyadic t
  have qpos : Γ ⊢[PRAAx] le one q := Common.one_le_of_pos hq
  have halign := double_aligned_index (Γ := Γ) q J k v
  have ht : Γ ⊢[PRAAx] le (unit u) (dyadic t) := pw_le_pw_exp Common.one_le_two halign.andE₁
  have hd : Γ ⊢[PRAAx] le one (dyadic t) := unit_positive (two*t)
  have hs : Γ ⊢[PRAAx] le (dyadic t) (unit (succ s)) :=
    pw_le_pw_exp Common.one_le_two (le_trans halign.andE₂ (Common.succ_le_succ (length_fits_schedule q J k v hk)))
  have bud : Γ ⊢[PRAAx] le (M*unit v) (unit u) :=
    le_congr (mul_comm _ _) (pw_add two v ℓ).eqSymm
      (mul_le_mul_left (unit v) (binary_length_correct (Γ := Γ) M).andE₁)
  have pay : Γ ⊢[PRAAx] le (M*unit v) H :=
    le_trans (le_trans bud ht) (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (dyadic t) qpos))
  have hH : Γ ⊢[PRAAx] le one H := Common.one_le_mul _ _ qpos hd
  have hHN : Γ ⊢[PRAAx] le H (cutoff q J s) := mul_le_mul_left q
    (le_trans hs (le_congr (one_mul _) (.eqRefl _)
      (mul_le_mul_right (unit (succ s)) (le_add_left one (anchor J)))))
  exact scheduled_short_cutoff_sampling q b J k v z H hq hb hk hz hH hHN pay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedTaylorPrunedSampling
