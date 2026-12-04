import IPRADerivations.AnalyticNumberTheory.GRH.Euler.RightLine.RetainedRightStridedPrefixDifference
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedEulerRectangularComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedPrimePowerEulerMesh

/-! The original strided short prefix is the same Dirichlet factor used
by the rectangular Euler comparison at its actual cutoff q*2^(32*t). -/

set_option autoImplicit false
set_option maxHeartbeats 530000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightShortCutoffAlignment

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum)
open ComplexQuarticDyadicTail (dyadic)
open ComplexQuarticVariation (weightedPhase)
open ChangedLevelPrimePrefix (prefixData subst_prefixData source_row)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open RawCharacterPrunedSampling (shortCutoff shortPrefix inputPrecision stridedComparisonCost)
open RetainedPrimePowerEulerMesh (weight_on_original_mesh)
open RetainedPrimePowerEulerLine (prefixSample)
open RetainedRightStridedPrefixDifference (prefixVertex rawVertex raw_difference_at_short_prefix)
open RetainedRightOrdinateDifference (inverseOrdinateStep)
open RetainedEulerRectangularComparison
  (dirichletHead originalProduct original_product_at_cutoff_clock)
open RetainedEulerSummedConvolution (cutoffDerivative rowBudget)
open RetainedEulerCutoffClock (cutoffClock clock_accepts_floor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Exact equality of the literal right-grid prefix and the normalized
real-coordinate representation of the original finite Dirichlet head. -/
theorem short_prefix_as_dirichlet_head (X q ordinal c K p S H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] prefixVertex X q ordinal c K p S H j ≐
      dirichletHead q ordinal c K p j (S*H) S X := by
  let A := prefixData q ordinal c K p (two*S) S j (S*H) S
  let B := prefixData q ordinal c K p two one j (S*H) S
  change Γ ⊢[PRAAx] sum CorrectedCharacterWeightedTail.body X A ≐ sum CorrectedCharacterWeightedTail.body X B
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simp only [A,B,Syn.shift,subst_prefixData,LeanProofs.IPRA.PTm.subst_mul,two,one,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh X) :: Γ.map Fm.shift
  have qp : Δ ⊢[PRAAx] sh q ≐ succ (pred (sh q)) :=
    Common.pos_of_one_le (Order.shift_one_le hq).wk
  have first := source_row (sh q) (sh ordinal) (sh c) (sh K) (sh p) (two*sh S) (sh S)
    (sh j) (sh S*sh H) (sh S) i qp
  have last := source_row (sh q) (sh ordinal) (sh c) (sh K) (sh p) two one
    (sh j) (sh S*sh H) (sh S) i qp
  have w := weight_on_original_mesh (Γ := Δ) (sh K) (sh S) (succ i) (Order.shift_one_le hS).wk
  exact first.eqTrans ((qmul_congr (.eqRefl _) (qmul_congr w (.eqRefl _))).eqTrans last.eqSymm)

/-- Side of the square used to bound the omitted pairs of the
rectangular product at the original strided cutoff. -/
def shortSide (t : PTm n) : PTm n := unit (num 16*t)

/-- The short cutoff is exactly q times the square of the short side. -/
theorem original_short_cutoff_square (q t : PTm n) :
    Γ ⊢[PRAAx] shortCutoff q (num 16*t) ≐ q*(shortSide t*shortSide t) := by
  let v := num 16*t
  change Γ ⊢[PRAAx] q*pw two (two*v) ≐ q*(unit v*unit v)
  exact congrMul (.eqRefl _) ((congrAp2 powF (show Γ ⊢[PRAAx] two*v ≐ v+v by ipra_ring) (.eqRefl _)).eqTrans
    (pw_add two v v))

theorem short_square_bound (q t : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (shortSide t*shortSide t) (shortCutoff q (num 16*t)) :=
  le_congr (one_mul _) (original_short_cutoff_square q t).eqSymm
    (mul_le_mul_right (shortSide t*shortSide t) hq)

/-- The original short length uses exactly the report modulus times
the dyadic power at exponent 32*t. -/
theorem original_short_cutoff_power (q t : PTm n) :
    Γ ⊢[PRAAx] shortCutoff q (num 16*t) ≐ q*unit (num 32*t) := by
  change Γ ⊢[PRAAx] q*pw two (two*(num 16*t)) ≐ q*pw two (num 32*t)
  exact congrMul (.eqRefl _) (congrAp2 powF (by ipra_ring) (.eqRefl _))

/-- An explicit bound on the binary length needed by the row estimates. -/
theorem short_cutoff_binary_length_bound (q t : PTm n) :
    Γ ⊢[PRAAx] le (binaryLength (shortCutoff q (num 16*t))) (binaryLength q+num 32*t) := by
  let X := shortCutoff q (num 16*t)
  let B := binaryLength q+num 32*t
  have hq := (binary_length_correct (Γ := Γ) q).andE₁
  have cap : Γ ⊢[PRAAx] le X (unit B) :=
    le_congr (original_short_cutoff_power q t).eqSymm (pw_add two (binaryLength q) (num 32*t)).eqSymm
      (mul_le_mul_right (unit (num 32*t)) hq)
  refine .orE (lt_or_le B (binaryLength X)) ?_ Prf.hyp0
  exact .botE _ (.impE (binary_length_minimal X B Prf.hyp0) cap.wk)

/-- The original tail starts inside the same cutoff when its height
fits in the dyadic part of the length. -/
theorem short_cutoff_height (q H t : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hH : Γ ⊢[PRAAx] le (binaryLength H) (num 32*t)) :
    Γ ⊢[PRAAx] le H (shortCutoff q (num 16*t)) :=
  le_trans (le_trans (binary_length_correct H).andE₁ (GaussianExponentialReference.unit_monotone hH))
    (le_congr (one_mul _) (original_short_cutoff_power q t).eqSymm (mul_le_mul_right (unit (num 32*t)) hq))

/-- Use the same short cutoff and the same generated root clock above
the input floor required to compare both original strided vertices. -/
theorem short_product_at_derivative (u t q ordinal c l p S H j : PTm n)
    (src : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q ordinal c p S)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c) :
    let X := shortCutoff q (num 16*t)
    let Y := shortSide t
    let B := binaryLength X
    let K := cutoffClock X (inputPrecision u X) p j (S*H) S
    Γ ⊢[PRAAx] distanceBounded
      (qmul (prefixSample X q ordinal c l K p j (S*H) S) (prefixVertex X q ordinal c K p S H j))
      (cutoffDerivative q ordinal c l K p j (S*H) S X)
      ((num 867*B)*(unit p*unit l)+(X*rowBudget X B l p)*(num 256*Y))
      ((num 256*Y)*(unit p*unit l)) := by
  let X := shortCutoff q (num 16*t)
  let K := cutoffClock X (inputPrecision u X) p j (S*H) S
  have read := short_prefix_as_dirichlet_head X q ordinal c K p S H j
    src.andE₁ src.andE₂.andE₂.andE₂.andE₂
  exact distance_congr (qmul_congr (.eqRefl _) read.eqSymm) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (original_product_at_cutoff_clock q ordinal c l (inputPrecision u X) p j (S*H) S X (shortSide t)
      src hc (unit_positive _) (short_square_bound q t src.andE₁))

/-- The adjacent raw quotient has the same short cutoff and the same
real-weight clock as the finite Euler product comparison. -/
theorem raw_difference_at_aligned_clock (u t q ordinal c p S H j : PTm n)
    (src : Γ ⊢[PRAAx] RetainedPrimePowerEulerLine.source q ordinal c p S)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c) (hj : Γ ⊢[PRAAx] lt j (two*(S*H)))
    (hut : Γ ⊢[PRAAx] le u t) (hStart : Γ ⊢[PRAAx] le H (shortCutoff q (num 16*t)))
    (hp : Γ ⊢[PRAAx] le (inputPrecision u (shortCutoff q (num 16*t))) p) :
    let X := shortCutoff q (num 16*t)
    let K := cutoffClock X (inputPrecision u X) p j (S*H) S
    Γ ⊢[PRAAx] distanceBounded
      (qmul (inverseOrdinateStep S)
        (qsub (rawVertex u q ordinal S H (succ j)) (rawVertex u q ordinal S H j)))
      (qmul (inverseOrdinateStep S)
        (qsub (prefixVertex X q ordinal c K p S H (succ j)) (prefixVertex X q ordinal c K p S H j)))
      ((two*S)*stridedComparisonCost q H (num 16)) (unit u) := by
  let X := shortCutoff q (num 16*t)
  exact raw_difference_at_short_prefix u t q ordinal c _ p S H j
    src.andE₁ src.andE₂.andE₁ src.andE₂.andE₂.andE₂.andE₂ hj hut hStart
    (le_trans (add_le_add_right (num 526) hp) hc)
    (clock_accepts_floor X (inputPrecision u X) p j (S*H) S) hp

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightShortCutoffAlignment
