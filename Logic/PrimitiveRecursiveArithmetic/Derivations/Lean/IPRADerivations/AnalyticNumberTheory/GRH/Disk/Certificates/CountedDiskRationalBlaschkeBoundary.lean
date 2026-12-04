import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskRationalBlaschke
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalNormSquareTransport
import IPRADerivations.Analysis.Names.Rates.Order.GaussianRationalLowerPerturbation
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants

/-! # Exact boundary and center values of the rational disk factor -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskRationalBlaschkeBoundary

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskRationalBlaschke (denominator factor denominator_distance)
open GaussianRationalHorner (canonical qmul qzero)
open GaussianRationalMetric (bounded qsub qnegative qnormSq qnormSq_represents qnormSq_canonical)
open GaussianRationalReciprocal (qone reciprocal bounded_product reciprocal_identity normNumerator)
open GaussianRationalConjugation (point point_sub point_mul point_one point_bound point_represents
    point_involution_canonical)
open GaussianRationalLowerBounds (lower lower_congr norm_positive)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalSyntheticDivision
    (qmul_congr qsub_congr qone_canonical qmul_zero_right qzero_add)
open GaussianRationalPowerAlgebra (qmul_commutative norm_one unit_bounded)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalProductWitness (norm_multiply qnormSq_congr)
open GaussianEuclideanDistanceName (fraction)
open RationalGaussianEmbedding (embed_congr embed_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At every query on the closed normalized disk, the denominator is
at least one fifteenth away from zero. -/
theorem denominator_lower (a z : PTm n)
    (ha : Γ ⊢[PRAAx] bounded a (num 14) (num 15)) (hz : Γ ⊢[PRAAx] bounded z one one) :
    Γ ⊢[PRAAx] lower (denominator a z) one (num 15) := by
  have h15 : Γ ⊢[PRAAx] le one (num 15) := Common.one_le_succ (num 14)
  have prod := bounded_product (point a) z (num 14) (num 15) one one
    h15 (le_refl one) (point_bound _ _ _ h15 ha) hz
  have cap := GaussianRationalReciprocal.bound_congr (.eqRefl _) (Common.mul_one_right _) (Common.mul_one_right _) prod
  have near := denominator_distance a z (num 14) (num 15) h15 cap
  have gap : Γ ⊢[PRAAx] monus (num 15) (num 14) ≐ one := by
    exact (congrMonus (show Γ ⊢[PRAAx] num 15 ≐ one+num 14 by ipra_ring) (.eqRefl _)).eqTrans (add_monus one (num 14))
  exact lower_congr (.eqRefl _) gap (.eqRefl _)
    (GaussianRationalLowerPerturbation.lower_near_unit _ _ _ h15
      (by ipra_le 1) near)

theorem factor_mul_denominator (a z : PTm n)
    (ha : Γ ⊢[PRAAx] bounded a (num 14) (num 15)) (hz : Γ ⊢[PRAAx] bounded z one one) :
    Γ ⊢[PRAAx] qmul (factor a z) (denominator a z) ≐ qsub z a := by
  let d := denominator a z
  have inv := reciprocal_identity d
    (norm_positive d one (num 15) (le_refl one) (Common.one_le_succ (num 14)) (denominator_lower a z ha hz))
  exact (qmul_associative (qsub z a) (reciprocal d) d).eqTrans
    ((qmul_congr (.eqRefl _) ((qmul_commutative (reciprocal d) d).eqTrans inv)).eqTrans
      (qmul_one_right _ (GaussianRationalMetric.qsub_canonical _ _)))

theorem factor_center (a : PTm n) (ha : Γ ⊢[PRAAx] bounded a (num 14) (num 15)) :
    Γ ⊢[PRAAx] factor a qzero ≐ qnegative a := by
  have denom : Γ ⊢[PRAAx] denominator a qzero ≐ qone :=
    (qsub_congr (.eqRefl _) (qmul_zero_right _)).eqTrans
      (GaussianRationalReconstruction.qsub_zero_right qone qone_canonical)
  have hz : Γ ⊢[PRAAx] bounded (qzero : PTm n) one one :=
    GaussianRationalMetric.bounded_of_same_denominator (le_refl one)
      (GaussianRationalHorner.zero_represents one)
      (le_congr ComplexLogarithmRemainder.normSq_zero.eqSymm (.eqRefl _) (zero_le _))
  have lhs := (qmul_congr (Γ := Γ) (.eqRefl (factor a qzero)) denom).eqTrans
    (qmul_one_right _ (GaussianRationalHorner.qmul_canonical _ _))
  exact lhs.eqSymm.eqTrans ((factor_mul_denominator a qzero ha hz).eqTrans
    (qzero_add _ (GaussianRationalMetric.qnegative_canonical _)))

private theorem conjugate_norm (q : PTm n) : Γ ⊢[PRAAx] qnormSq (point q) ≐ qnormSq q := by
  let x := rawGaussian q
  let D := rawDen q
  have hD := raw_den_positive (Γ := Γ) q
  have hQ := raw_represents (Γ := Γ) q
  have hD2 := GaussianRationalHorner.positive_product _ _ hD hD
  apply RationalFiniteSum.canonical_equal _ _ _ _ (D*D) (D*D)
    (qnormSq_canonical _) (qnormSq_canonical _)
    (qnormSq_represents _ _ _ hD (point_represents _ _ _ hD hQ))
    (qnormSq_represents _ _ _ hD hQ) hD2 hD2
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat]
  rw [natEq (GaussianRationalReciprocal.norm_conjugate (Γ := Γ) x)]

/-- Reflection preserves the linear factor norm on the exact unit
circle for every canonical root, independently of its radius. -/
theorem unit_boundary_norm (a z : PTm n) (hca : Γ ⊢[PRAAx] canonical a)
    (hcz : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] qnormSq z ≐ fraction one one) :
    Γ ⊢[PRAAx] qnormSq (qsub z a) ≐ qnormSq (denominator a z) := by
  let d := denominator a z
  have circle : Γ ⊢[PRAAx] qmul z (point z) ≐ qone :=
    (GaussianRationalNormSquareTransport.actual_squared_norm z).eqTrans ((embed_congr hz).eqTrans embed_one)
  have conjD : Γ ⊢[PRAAx] point d ≐ qsub qone (qmul a (point z)) :=
    (point_sub qone _).eqTrans (qsub_congr point_one
      ((point_mul _ _).eqTrans (qmul_congr (point_involution_canonical a hca) (.eqRefl _))))
  have rotate : Γ ⊢[PRAAx] qmul z (qmul a (point z)) ≐ a :=
    (qmul_congr (.eqRefl _) (qmul_commutative _ _)).eqTrans
      ((qmul_associative _ _ _).eqSymm.eqTrans
        ((qmul_congr circle (.eqRefl _)).eqTrans
          ((qmul_commutative _ _).eqTrans (qmul_one_right a hca))))
  have numerator : Γ ⊢[PRAAx] qmul z (point d) ≐ qsub z a :=
    (qmul_congr (.eqRefl _) conjD).eqTrans
      ((GaussianRationalRoundedPower.multiplication_difference _ _ _).eqSymm.eqTrans
        (qsub_congr (qmul_one_right z hcz) rotate))
  exact (qnormSq_congr numerator.eqSymm).eqTrans
    ((norm_multiply z (point d)).eqTrans
      ((RationalAlgebra.multiply_congr hz (conjugate_norm d)).eqTrans
        ((RationalAlgebra.multiply_commutative _ _).eqTrans
          (RationalSumConstants.multiply_one_right _ (qnormSq_canonical _)))))

/-- On the exact normalized circle the actual rational factor has
squared norm one. -/
theorem factor_boundary (a z : PTm n) (hca : Γ ⊢[PRAAx] canonical a) (hcz : Γ ⊢[PRAAx] canonical z)
    (ha : Γ ⊢[PRAAx] bounded a (num 14) (num 15))
    (hz : Γ ⊢[PRAAx] qnormSq z ≐ fraction one one) :
    Γ ⊢[PRAAx] qnormSq (factor a z) ≐ fraction one one := by
  let d := denominator a z
  have numNorm := unit_boundary_norm a z hca hcz hz
  have inverse := reciprocal_identity d
    (norm_positive d one (num 15) (le_refl one) (Common.one_le_succ (num 14))
      (denominator_lower a z ha (unit_bounded z hz)))
  exact (norm_multiply (qsub z a) (reciprocal d)).eqTrans
    ((RationalAlgebra.multiply_congr numNorm (.eqRefl _)).eqTrans
      ((norm_multiply d (reciprocal d)).eqSymm.eqTrans
        ((qnormSq_congr inverse).eqTrans norm_one)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskRationalBlaschkeBoundary
