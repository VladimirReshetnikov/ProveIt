import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorEuler
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorRadialStep
import IPRADerivations.Analysis.RationalArithmetic.Norms.PolynomialNorms.GaussianNormFiberDivisibility

/-! # Reciprocal comparison for the literal finite Mercator slope -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorSlope

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr length)
open GaussianRationalHorner (canonical qadd qmul qzero evaluate horner horner_succ hornerF qmul_canonical)
open GaussianRationalSyntheticDivision (qone qone_canonical qzero_add qzero_canonical qmul_zero_right
  qmul_congr qadd_congr qsub_congr qadd_sub_cancel quotient quotient_length quotient_recurrence)
open GaussianRationalMetric (bounded qnegative qnegative_canonical qsub)
open GaussianRationalReciprocal (normNumerator reciprocal reciprocal_identity power power_succ
  power_canonical bounded_power bounded_negative bound_congr bounded_product)
open GaussianRationalLowerBounds (lower reciprocal_identity_of_lower inverse_bound)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalOrbitMoments (powerBody powerSum telescope)
open GaussianRationalFirstOrderPolynomial (slope slope_canonical)
open GaussianFiniteLogarithmPolynomial (polynomial coefficient coefficient_canonical polynomial_positive_coefficient)
open GaussianRationalMatrixFiniteSums (minusOne negative_as_minusOne)
open GaussianReciprocalHorner (qmul_one_right qmul_associative qadd_commutative)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianNormFiberDivisibility (multiply_inverse_cancel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem slope_zero (d : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] slope (polynomial d) qzero d ≐ qone := by
  let C := polynomial d
  let Q := quotient C qzero d
  let j := pred d
  have hds := Common.pos_of_one_le hd
  have hj : Γ ⊢[PRAAx] lt j d := lt_congr (.eqRefl _) hds.eqSymm (le_refl _)
  have index : Γ ⊢[PRAAx] monus d (succ zero) ≐ j :=
    (congrMonus hds (.eqRefl _)).eqTrans
      ((succ_monus_succ j zero).eqTrans (monus_zero j))
  have scale := GaussianRationalNaturalScale.natScale_one_canonical (Γ := Γ)
    (coefficient (zero : PTm n)) (coefficient_canonical zero)
  have c0 : Γ ⊢[PRAAx] coefficient (zero : PTm n) ≐ qone :=
    scale.eqSymm.eqTrans ((CountedDiskMercatorEuler.weighted_coefficient zero).eqTrans
      GaussianRationalParityPower.parity_zero)
  have e : Γ ⊢[PRAAx] entry C j ≐ qone :=
    (entry_congr (.eqRefl _) index.eqSymm).eqTrans ((polynomial_positive_coefficient d zero hd).eqTrans c0)
  have qe : Γ ⊢[PRAAx] entry Q j ≐ qone :=
    (quotient_recurrence C qzero d j hj).eqTrans
      ((qadd_congr (qmul_zero_right _) e).eqTrans (qzero_add _ qone_canonical))
  change Γ ⊢[PRAAx] horner Q qzero (length Q) ≐ qone
  exact (congrAp3 hornerF ((quotient_length C qzero d).eqTrans hds) (.eqRefl _) (.eqRefl _)).eqTrans
    ((horner_succ Q qzero j).eqTrans
      ((qadd_congr (qmul_zero_right _) qe).eqTrans (qzero_add _ qone_canonical)))

private theorem slope_alt (d w : PTm n) (hw : Γ ⊢[PRAAx] le one (normNumerator w)) :
    Γ ⊢[PRAAx] slope (polynomial d) w d ≐ powerSum (qnegative w) d := by
  let s := slope (polynomial d) w d
  let t := powerSum (qnegative w) d
  have inv := reciprocal_identity w hw
  have left := multiply_inverse_cancel w (reciprocal w) s inv (slope_canonical _ _ _)
  have right := multiply_inverse_cancel w (reciprocal w) t inv
    (GaussianRationalFiniteSum.sum_canonical powerBody d (qnegative w))
  have e : Γ ⊢[PRAAx] qmul w s ≐ qmul w t :=
    (CountedDiskMercatorEuler.euler_value d w).eqTrans (qmul_commutative t w)
  exact left.eqSymm.eqTrans ((qmul_congr (.eqRefl _) e).eqTrans right)

private theorem negative_product (a b : PTm n) : Γ ⊢[PRAAx]
    qmul (qnegative a) b ≐ qnegative (qmul a b) :=
  (qmul_congr (negative_as_minusOne a) (.eqRefl _)).eqTrans
    ((qmul_associative minusOne a b).eqTrans (negative_as_minusOne _).eqSymm)

private theorem sub_negated_one (w : PTm n) : Γ ⊢[PRAAx]
    qsub (qnegative w) qone ≐ qnegative (qadd qone w) :=
  (qadd_congr (negative_as_minusOne w) (negative_as_minusOne qone)).eqTrans
    ((qmul_add minusOne w qone).eqSymm.eqTrans
      ((qmul_congr (.eqRefl _) (qadd_commutative _ _)).eqTrans (negative_as_minusOne _).eqSymm))

/-- The original synthetic slope times the affine value leaves exactly the
first omitted alternating power. The zero basepoint is included. -/
theorem slope_times_affine (d w : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hw : Γ ⊢[PRAAx] canonical w) : Γ ⊢[PRAAx]
    qmul (qadd qone w) (slope (polynomial d) w d) ≐ qsub qone (power (qnegative w) d) := by
  let a := qadd qone w
  let s := slope (polynomial d) w d
  let z := qnegative w
  let p := power z d
  refine .orE (lt_or_le zero (normNumerator w)) ?_ ?_
  · let Δ := lt zero (normNumerator w) :: Γ
    have law : Δ ⊢[PRAAx] qmul (qsub z qone) (powerSum z d) ≐ qsub p qone :=
      (qmul_commutative _ _).eqTrans (telescope z d)
    have neg : Δ ⊢[PRAAx] qnegative (qmul a s) ≐ qsub p qone :=
      (negative_product a s).eqSymm.eqTrans
        ((qmul_congr (sub_negated_one w).eqSymm (slope_alt d w Prf.hyp0)).eqTrans law)
    have signed : Δ ⊢[PRAAx] qnegative (qnegative (qmul a s)) ≐ qnegative (qsub p qone) := by
      ipra_congr (qnegative (var 0) : PTm 1) with [neg]
    exact (GaussianDeterminantSignTransport.negative_involution _ (qmul_canonical _ _)).eqSymm.eqTrans
      (signed.eqTrans (GaussianRationalDistanceOrder.reversed_difference p qone))
  · let Δ := le (normNumerator w) zero :: Γ
    have hn : Δ ⊢[PRAAx] normNumerator w ≐ zero := le_antisymm Prf.hyp0 (zero_le _)
    have wz : Δ ⊢[PRAAx] w ≐ qzero :=
      GaussianRationalFiniteRoots.canonical_zero_of_norm_zero w hw.wk hn
    have sz : Δ ⊢[PRAAx] s ≐ qone := by
      have e : Δ ⊢[PRAAx] s ≐ slope (polynomial d) qzero d := by
        ipra_congr (slope (var 0) (var 1) (var 2) : PTm 3) with [Prf.eqRefl (polynomial d), wz, Prf.eqRefl d]
      exact e.eqTrans (slope_zero d hd.wk)
    have nz : Δ ⊢[PRAAx] z ≐ qzero := by
      have h : Δ ⊢[PRAAx] z ≐ qnegative qzero := by
        ipra_congr (qnegative (var 0) : PTm 1) with [wz]
      exact h.eqTrans ((negative_as_minusOne _).eqTrans (qmul_zero_right _))
    have pz : Δ ⊢[PRAAx] p ≐ qzero :=
      (congrAp2 GaussianRationalReciprocal.powerF (Common.pos_of_one_le hd.wk) nz).eqTrans
        ((power_succ _ _).eqTrans (qmul_zero_right _))
    have az : Δ ⊢[PRAAx] a ≐ qone :=
      (qadd_congr (.eqRefl _) wz).eqTrans (GaussianReciprocalHorner.qadd_zero_right _ qone_canonical)
    exact (qmul_congr az sz).eqTrans ((qmul_one_right _ qone_canonical).eqTrans
      ((qsub_congr (.eqRefl _) pz).eqTrans
        (GaussianRationalReconstruction.qsub_zero_right _ qone_canonical)).eqSymm)

/-- The error of the actual finite slope relative to the reciprocal is a
single first omitted power times the reciprocal. -/
theorem slope_reciprocal_identity (d w D : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hw : Γ ⊢[PRAAx] canonical w) (hD : Γ ⊢[PRAAx] le one D)
    (ha : Γ ⊢[PRAAx] lower (qadd qone w) one D) : Γ ⊢[PRAAx]
    qsub (slope (polynomial d) w d) (reciprocal (qadd qone w)) ≐
      qmul (reciprocal (qadd qone w)) (qnegative (power (qnegative w) d)) := by
  let a := qadd qone w
  let r := reciprocal a
  let s := slope (polynomial d) w d
  let p := power (qnegative w) d
  have inv := reciprocal_identity_of_lower a one D (le_refl _) hD ha
  have cancel := multiply_inverse_cancel a r s inv (slope_canonical _ _ _)
  have sr : Γ ⊢[PRAAx] s ≐ qmul r (qsub qone p) :=
    cancel.eqSymm.eqTrans (qmul_congr (.eqRefl _) (slope_times_affine d w hd hw))
  have r1 : Γ ⊢[PRAAx] qmul r qone ≐ r :=
    qmul_one_right _ (GaussianRationalReciprocal.reciprocal_canonical _)
  exact (qsub_congr sr r1.eqSymm).eqTrans
    ((multiplication_difference r _ _).eqTrans
      (qmul_congr (.eqRefl _) (qadd_sub_cancel qone (qnegative p) (qnegative_canonical p))))

/-- Explicit geometric decay for the original finite slope on a strict disk. -/
theorem slope_reciprocal_error (d w D : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hw : Γ ⊢[PRAAx] canonical w) (hD : Γ ⊢[PRAAx] le one D)
    (ha : Γ ⊢[PRAAx] lower (qadd qone w) one D)
    (hb : Γ ⊢[PRAAx] bounded w (pred D) D) : Γ ⊢[PRAAx]
    GaussianRationalMetric.distanceBounded (slope (polynomial d) w d)
      (reciprocal (qadd qone w)) (D*pw (pred D) d) (pw D d) := by
  let p := power (qnegative w) d
  let r := reciprocal (qadd qone w)
  have hp := bounded_power (qnegative w) (pred D) D d hD (bounded_negative w _ _ hD hb)
  have hpow : Γ ⊢[PRAAx] le one (pw D d) := BlockChain.one_le_pw' hD d
  have h := bounded_product r (qnegative p) D one (pw (pred D) d) (pw D d)
    (le_refl _) hpow (inverse_bound _ _ _ (le_refl _) hD ha) (bounded_negative p _ _ hpow hp)
  exact bound_congr (slope_reciprocal_identity d w D hd hw hD ha).eqSymm
    (.eqRefl _) (mul_comm one _ |>.eqTrans (Common.mul_one_right _)) h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorSlope
