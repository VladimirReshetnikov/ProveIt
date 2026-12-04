import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedRawPrefixDerivativeComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedEulerRectangularComparison

/-! Finite raw divided differences and ordinary Euler products on the same cutoff and clock. -/

set_option autoImplicit false
set_option maxHeartbeats 530000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRawPrefixEulerComparison

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNamedDifference (negative_distance)
open GaussianRationalDistanceOrder (distance_radius_mono distance_symmetric)
open GaussianRationalHorner (positive_product qmul)
open GaussianRationalMetric (distanceBounded qnegative qsub)
open GaussianReconstructionRoots (distance_triangle)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RawCharacterPrunedSampling (shortPrefix)
open RetainedEulerCutoffClock (cutoffClock)
open RetainedEulerRectangularComparison (originalProduct original_product_at_cutoff_clock)
open RetainedEulerSummedConvolution (rowBudget)
open RetainedPhaseIncrementSamples (errorNumerator)
open RetainedPrimePowerEulerLine (source)
open RetainedRawPrefixDerivativeComparison (raw_prefix_derivative)
open RetainedRightOrdinateDifference (inverseOrdinateStep)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- On any shared positive cutoff, the actual raw prefix quotient
approximates the negative product of the original raw Dirichlet and Euler
heads. The two numerators pay the forward difference and finite convolution,
respectively. -/
theorem raw_prefix_against_euler_product (q o c p floor b tpos tneg D r Y : PTm n)
    (hsource : Γ ⊢[PRAAx] source q o c p D)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor p) c)
    (hb : Γ ⊢[PRAAx] le one b)
    (hBD : Γ ⊢[PRAAx] le (binaryLength (succ r)) D)
    (hY : Γ ⊢[PRAAx] le one Y) (hYY : Γ ⊢[PRAAx] le (Y*Y) (succ r)) :
    let X := succ r
    let K := cutoffClock X floor p tpos tneg D
    let B := binaryLength X
    let U := unit p
    let E := D*U
    let H := num 256*Y
    let A := num 32*(B*B)*U+(num 32*D+num 4*(B+num 6))*D
    let C := num 867*B*(U*U)+(X*rowBudget X B p p)*H
    Γ ⊢[PRAAx] distanceBounded
      (qmul (inverseOrdinateStep D) (qsub
        (shortPrefix X q o c K p (two*b) b (succ tpos) tneg D)
        (shortPrefix X q o c K p (two*b) b tpos tneg D)))
      (qnegative (originalProduct q o c p K p tpos tneg D X))
      (A*(H*(U*U))+C*E) (E*(H*(U*U))) := by
  intro X K B U E H A C
  have hq := hsource.andE₁
  have ho := hsource.andE₂.andE₁
  have h552 := hsource.andE₂.andE₂.andE₁
  have hD := hsource.andE₂.andE₂.andE₂.andE₂
  have hp := unit_positive (Γ := Γ) p
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ hD hp
  have hOriginal := positive_product _ _ (positive_product _ _ hE hp) hp
  have hH : Γ ⊢[PRAAx] le one (H*(U*U)) :=
    positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 255)) hY) (positive_product _ _ hp hp)
  have raw := raw_prefix_derivative q o c K p p p p b tpos tneg D r B
    (Common.pos_of_one_le hq) ho h552 hb hD (binary_length_correct X).andE₁ hBD
    (le_refl p) (le_refl p) (le_refl p) (le_refl p)
  have forwards := distance_radius_mono _ _ _ _ A E hOriginal hE
    (le_of_eq_add (d := zero) (by dsimp only [A,E,U,errorNumerator]; ipra_ring)) raw
  have product := original_product_at_cutoff_clock q o c p floor p tpos tneg D X Y hsource hc hY hYY
  have backwards := negative_distance _ _ C (H*(U*U)) hH
    (distance_symmetric _ _ C (H*(U*U)) hH product)
  exact distance_triangle _ _ _ A E C (H*(U*U)) hE hH forwards backwards

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRawPrefixEulerComparison
