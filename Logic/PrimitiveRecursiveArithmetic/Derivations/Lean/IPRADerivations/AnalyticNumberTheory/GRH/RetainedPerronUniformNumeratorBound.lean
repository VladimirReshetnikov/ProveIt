import IPRADerivations.AnalyticNumberTheory.GRH.RetainedPerronRatioSampleBound
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedPerronHarmonicPowerBound
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedPerronCommonPowerAtRadius
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedPerronNumeratorPolynomial

/-! Uniform magnitude of the common finite Perron numerator on either closing half-plane. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronUniformNumeratorBound

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono bounded_radius_mono_den)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianExponentialReference (recode_fixed)
open GaussianFactorBudget (power_positive)
open GaussianFastValueCut (exponent)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus multiply_at product_distance)
open GaussianRationalDistanceOrder (distance_congr norm_from_distance_same reversed_difference)
open GaussianRationalHorner (canonical evaluate qadd qmul qzero qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded qnegative qnegative_canonical qsub qsub_canonical)
open GaussianRationalNaturalScale (naturalPoint natScale_as_product)
open GaussianRationalPowerAlgebra (qmul_shuffle)
open GaussianRationalReciprocal (bound_congr bounded_negative bounded_product bounded_product_one_left)
open GaussianRationalSyntheticBounds (natCode)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr qzero_add)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianReconstructionRoots (difference_chain)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianNamedNaturalScale (natural_point_bound)
open RationalArgmin (rationalLE)
open RawCharacterCommonTaylorRow (commonRow)
open RawCharacterNamedAnchorExponential (nameF data inversePower)
open RetainedKernelNumeratorPolynomial (mesh degreeCount)
open RetainedPerronCommonPowerAtRadius (common_power_against_sample common_unit_power_against_sample
  common_row_argument_congr common_row_factored)
open RetainedPerronHarmonicPowerBound (harmonic_power_sample_bound)
open RetainedPerronNumeratorPolynomial (numeratorBuffer numerator_at)
open RetainedPerronRatioSampleBound (ratio_product_sample_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem zero_minus (z : PTm n) : Γ ⊢[PRAAx] qsub qzero z ≐ qnegative z :=
  qzero_add _ (qnegative_canonical z)

private theorem reverse_shift (z a : PTm n) :
    Γ ⊢[PRAAx] qsub (qnegative (qsub z a)) a ≐ qnegative z := by
  have r : Γ ⊢[PRAAx] qsub (qnegative (qsub z a)) a ≐ qadd (qsub qzero a) (qsub a z) :=
    (qadd_congr (reversed_difference z a) (zero_minus a).eqSymm).eqTrans
      (qadd_commutative (qsub a z) (qsub qzero a))
  exact r.eqTrans ((difference_chain qzero a z).eqTrans (zero_minus z))

private theorem finite_factor_bound {p q v S : PTm n}
    (h : Γ ⊢[PRAAx] distanceBounded q v (num 6) (unit p))
    (b : Γ ⊢[PRAAx] bounded v S one) : Γ ⊢[PRAAx] bounded q (S+num 6) one := by
  have hp := unit_positive (Γ := Γ) p
  have lift : Γ ⊢[PRAAx] bounded v (S*unit p) (unit p) :=
    bounded_radius_mono _ _ _ _ _ (le_refl one) hp
      (le_congr (.eqRefl _) (Common.mul_one_right _).eqSymm (le_refl _)) b
  have e := le_congr (Common.mul_one_right (num 6)) (.eqRefl _) (mul_le_mul_left (num 6) hp)
  exact bounded_radius_mono _ _ _ _ _ hp (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (by ipra_ring) (Common.add_le_add e (le_refl (S*unit p))))
    (norm_from_distance_same hp h lift)

/-- The polynomial observation precision depends on the log bound and
the radius of the rectangle. It is independent of the refined grid. -/
def sidePrecision (G V : PTm n) : PTm n :=
  binaryLength (num 12*pw (num 3) (G*V)+num 46)

theorem side_precision_paid (G V : PTm n) :
    Γ ⊢[PRAAx] le (num 12*pw (num 3) (G*V)+num 46) (unit (sidePrecision G V)) :=
  (binary_length_correct _).andE₁

/-- With a common precision paid once for the disk, the actual physical
numerator has magnitude at most 2B³/N² on the half-plane chosen by B,N. -/
theorem numerator_bound_at (p B N G V z : PTm n) (left : Bool)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N)
    (hBG : Γ ⊢[PRAAx] le B (unit G)) (hNG : Γ ⊢[PRAAx] le N (unit G))
    (hz : Γ ⊢[PRAAx] bounded z V one)
    (hw : Γ ⊢[PRAAx] bounded (qsub z (naturalPoint two)) V one)
    (order : Γ ⊢[PRAAx] if left then le N B else le B N)
    (sign : Γ ⊢[PRAAx] if left then rationalLE (fstT (qsub z (naturalPoint two))) (natCode zero)
      else rationalLE (natCode zero) (fstT (qsub z (naturalPoint two))))
    (pay : Γ ⊢[PRAAx] le (num 12*pw (num 3) (G*V)+num 46) (unit p)) :
    Γ ⊢[PRAAx] bounded (evaluate (numeratorBuffer (mesh p G V) (degreeCount p G V) B N) z)
      (two*pw B (num 3)) (pw N two) := by
  let j := mesh p G V
  let M := degreeCount p G V
  let w := qsub z (naturalPoint two)
  let X := data B (qnegative w)
  let Y := data N w
  let k := exponent (multiplyModulus nameF nameF X Y) p
  let a := ap2 nameF k X
  let b := ap2 nameF k Y
  let f := commonRow j M B two (qnegative z)
  let g := commonRow j M N zero w
  let L := pw (num 3) (G*V)
  let P := pw N two
  let C := pw B (num 3)
  let I := inversePower two N
  let U := unit p
  have hU : Γ ⊢[PRAAx] le one U := unit_positive p
  have hP : Γ ⊢[PRAAx] le one P := power_positive N two hN
  have hk : Γ ⊢[PRAAx] le p k := le_add_right p _
  have cw : Γ ⊢[PRAAx] canonical w := qsub_canonical _ _
  have negW : Γ ⊢[PRAAx] bounded (qnegative w) V one := bounded_negative _ _ _ (le_refl one) hw
  have negZ : Γ ⊢[PRAAx] bounded (qnegative z) V one := bounded_negative _ _ _ (le_refl one) hz
  have geom : Γ ⊢[PRAAx] qsub (qnegative w) (naturalPoint two) ≐ qnegative z := reverse_shift z (naturalPoint two)
  have df : Γ ⊢[PRAAx] distanceBounded f a (num 6) U :=
    distance_congr (common_row_argument_congr j M B two geom) (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (common_power_against_sample p B two (qnegative w) G V k hB hBG (qnegative_canonical w)
        (bound_congr geom.eqSymm (.eqRefl _) (.eqRefl _) negZ) hk)
  have dg : Γ ⊢[PRAAx] distanceBounded g b (num 6) U :=
    common_unit_power_against_sample p N w G V k hN hNG cw hw hk
  have hA : Γ ⊢[PRAAx] bounded a L one :=
    harmonic_power_sample_bound k B (qnegative w) G V hB hBG negW
  have hG' : Γ ⊢[PRAAx] bounded g (L+num 6) one :=
    finite_factor_bound dg (harmonic_power_sample_bound k N w G V hN hNG hw)
  have near := product_distance f a g b (num 6) (num 6) U (L+num 6) L hU df dg hG' hA
  have read : Γ ⊢[PRAAx] ap2 (multiplyF nameF nameF) p (multiplyData nameF nameF X Y) ≐ qmul a b :=
    (multiply_at nameF nameF X Y p).eqTrans (recode_fixed _ (qmul_canonical a b))
  have ratio := bound_congr read (.eqRefl _) (.eqRefl _)
    (ratio_product_sample_bound p B N w left hB hN cw order sign)
  have product : Γ ⊢[PRAAx] bounded (qmul f g) (U+(num 12*L+num 46)) U :=
    bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) (norm_from_distance_same hU near ratio)
  have cap : Γ ⊢[PRAAx] bounded (qmul f g) two one :=
    bounded_radius_mono _ _ _ _ _ hU (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (by ipra_ring) (Common.add_le_add (le_refl U) pay)) product
  have weight : Γ ⊢[PRAAx] bounded (qmul (naturalPoint C) I) C P :=
    bound_congr (.eqRefl _) (Common.mul_one_right C) (.eqRefl _)
      (bounded_product_one_left hP (natural_point_bound C) (radius_bounded one P hP))
  have hM : Γ ⊢[PRAAx] le one M := le_trans (Common.one_le_succ p) (le_add_right _ _)
  have eq : Γ ⊢[PRAAx] evaluate (numeratorBuffer j M B N) z ≐ qmul (qmul (naturalPoint C) I) (qmul f g) :=
    (numerator_at j M B N z hM).eqTrans
      ((qmul_congr (natScale_as_product C f) (common_row_factored j M N two w)).eqTrans
        (qmul_shuffle (naturalPoint C) f I g))
  exact bound_congr eq.eqSymm (mul_comm C two) (Common.mul_one_right P)
    (bounded_product _ _ _ _ _ _ hP (le_refl one) weight cap)

/-- Integer cap usable directly by the finite outer-side summation. -/
theorem numerator_side_cap (B N G V z : PTm n) (left : Bool)
    (hB : Γ ⊢[PRAAx] le one B) (hN : Γ ⊢[PRAAx] le one N)
    (hBG : Γ ⊢[PRAAx] le B (unit G)) (hNG : Γ ⊢[PRAAx] le N (unit G))
    (hz : Γ ⊢[PRAAx] bounded z V one)
    (hw : Γ ⊢[PRAAx] bounded (qsub z (naturalPoint two)) V one)
    (order : Γ ⊢[PRAAx] if left then le N B else le B N)
    (sign : Γ ⊢[PRAAx] if left then rationalLE (fstT (qsub z (naturalPoint two))) (natCode zero)
      else rationalLE (natCode zero) (fstT (qsub z (naturalPoint two)))) :
    let p := sidePrecision G V
    Γ ⊢[PRAAx] bounded (evaluate (numeratorBuffer (mesh p G V) (degreeCount p G V) B N) z)
      (two*pw B (num 3)) one :=
  bounded_radius_mono_den (le_refl one) (power_positive N two hN)
    (numerator_bound_at (sidePrecision G V) B N G V z left hB hN hBG hNG hz hw order sign
      (side_precision_paid G V))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedPerronUniformNumeratorBound
