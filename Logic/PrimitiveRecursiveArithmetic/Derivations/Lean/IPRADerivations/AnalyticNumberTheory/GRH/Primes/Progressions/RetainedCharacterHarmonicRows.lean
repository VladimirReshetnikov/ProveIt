import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterProgressionColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.ComparatorHarmonicProgressions
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedComparatorHarmonicRetiming
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Selberg.FactorialError

/-! The original retained prime-power rows inherit character
orthogonality on the shared comparator factorial denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterHarmonicRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorialError (S_le)
open LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum (subst_gcd')
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GeneratedExponentTables (count subst_count)
open GammaEulerMesh (factorial_positive)
open GaussianCoefficientNameBounds (unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_congr radius_bounded radius_multiply)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalRiemannRefinement (sum_distance)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalFiniteSum (sum subst_sum)
open NonprincipalExponentCoefficient (subst_naturalPoint)
open RetainedCharacterColumn (characterColumn columnData)
open RetainedCharacterColumnCancellation (columnPrecision)
open RetainedCharacterProgressionColumn (residueBit progressionValue subst_progressionValue column_against_progression)
open RetainedComparatorHarmonicRetiming (sharedHarmonicPoint subst_sharedHarmonicPoint comparator_harmonic_geometry)
open PrimePowerCutoffTable (baseAt exponentAt powerAt retainedIndices retainedCount cutoffTable cutoff_retained cutoff_table_row
  shift_retainedCount shift_cutoffTable)
open ComparatorHarmonicProgressions (harmonic_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The base and prime-power fields of a live comparator row are positive
and both are bounded by the original cutoff. -/
theorem cutoff_fields (y i : PTm n) (hi : Γ ⊢[PRAAx] lt i (retainedCount y)) :
    let row := entry (cutoffTable y) i
    Γ ⊢[PRAAx] (le one (fstT row) ⋏ le (fstT row) y) ⋏ (le one (sndT row) ⋏ le (sndT row) y) := by
  let j := entry (retainedIndices y) i
  let row := entry (cutoffTable y) i
  let b := baseAt y j
  let e := exponentAt y j
  let v := powerAt y j
  have L := cutoff_retained y i hi
  have E := cutoff_table_row y i hi
  have rb : Γ ⊢[PRAAx] fstT row ≐ b := (congrFst E).eqTrans (fst_pair b v)
  have rv : Γ ⊢[PRAAx] sndT row ≐ v := (congrSnd E).eqTrans (snd_pair b v)
  have bp : Γ ⊢[PRAAx] le one b := le_trans Common.one_le_two L.andE₁.andE₁
  have bv : Γ ⊢[PRAAx] le b v := le_congr (pw_one b) (.eqRefl v) (pw_le_pw_exp bp L.andE₂.andE₁)
  exact .andI (.andI (le_congr (.eqRefl _) rb.eqSymm bp)
    (le_congr rb.eqSymm (.eqRefl _) (le_trans bv L.andE₂.andE₂)))
    (.andI (le_congr (.eqRefl _) rv.eqSymm (le_trans bp bv)) (le_congr rv.eqSymm (.eqRefl _) L.andE₂.andE₂))

private theorem harmonic_cap (b M L : PTm n) (hb : Γ ⊢[PRAAx] le (M*b) L) :
    Γ ⊢[PRAAx] bounded (sharedHarmonicPoint b M L) L one := by
  let F := fact L
  let A := harmonicLogNumerator M b F
  have f := factorial_positive (Γ := Γ) L
  have u : Γ ⊢[PRAAx] le A (L*F) :=
    le_trans (Common.monus_le_self _ _) (le_trans (S_le (M*b) F) (mul_le_mul_right F hb))
  exact bounded_radius_mono _ _ _ _ _ f (le_refl one)
    (le_congr (Common.mul_one_right A).eqSymm (.eqRefl _) u) (radius_bounded A F f)

/-- At each actual row, multiplication by the comparator harmonic weight
pays at most the factorial horizon times the original column error. -/
theorem weighted_row_error (q p b z M L s : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hz : Γ ⊢[PRAAx] le one z)
    (hL : Γ ⊢[PRAAx] le (M*b) L) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q s)) p) :
    Γ ⊢[PRAAx] distanceBounded (qmul (sharedHarmonicPoint b M L) (characterColumn q p z))
      (qmul (sharedHarmonicPoint b M L) (progressionValue q z)) L (pw two s) :=
  distance_congr (.eqRefl _) (.eqRefl _) (Common.mul_one_right L) (.eqRefl _)
    (distance_mul_left_one (unit_positive s) (harmonic_cap b M L hL) (column_against_progression q p z s hq hz hp))

/-- The progression reference in the weighted row is the actual
integer numerator of the comparator on its original factorial scale. -/
theorem weighted_reference (q z b M L : PTm n) :
    Γ ⊢[PRAAx] qmul (sharedHarmonicPoint b M L) (progressionValue q z) ≐
      radiusPoint (succ (count q)*(harmonicLogNumerator M b (fact L)*residueBit z q)) (fact L) := by
  let F := fact L
  let A := harmonicLogNumerator M b F
  let N := succ (count q)
  let g := residueBit z q
  have step : Γ ⊢[PRAAx] qmul (sharedHarmonicPoint b M L) (progressionValue q z) ≐ radiusPoint (A*(N*g)) (F*one) :=
    radius_multiply A F (N*g) one (factorial_positive L) (le_refl one)
  change _ ⊢[PRAAx] _ ≐ radiusPoint (N*(A*g)) F
  exact step.eqTrans (radius_congr (by ipra_ring) (Common.mul_one_right F))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterHarmonicRows
