import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorRadialStep
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Poisson.CountedDiskPoissonSeries
import IPRADerivations.Analysis.Beta.EulerProducts.GaussianEulerBetaProductPascal
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorDeficit
import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianRationalGeometricPowerTail

/-! # Tail of the derivative of the finite Mercator sum -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorDerivativeTail

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qmul qadd qzero qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded qsub qnegative subst_bounded qnegative_canonical)
open GaussianRationalReciprocal (qone reciprocal reciprocal_canonical bound_congr bounded_negative
  bounded_product_one_left bounded_power)
open GaussianRationalLowerBounds (lower inverse_bound reciprocal_identity_of_lower)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr reverse_difference qone_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalOrbitMoments (powerSum)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteSum (sum subst_sum)
open CountedDiskMercatorDerivative (factorTerm factorBody factorSum factor_at derivative_polynomial)
open CountedDiskMercatorSum (seriesData subst_seriesData polynomial slopesBounded)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open RetainedHorizontalLogDerivativePolynomial (derivative)
open CountedDiskMercatorNormalization (affine subst_affine)
open CountedDiskPoissonSeries (geometricValue geometric_error_identity)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def exactFactor (slope ξ : PTm n) : PTm n := qmul slope (reciprocal (affine slope ξ))
ipra_subst exactFactor

private theorem geometric_affine (slope ξ B : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hpos : Γ ⊢[PRAAx] lower (affine slope ξ) one B) : Γ ⊢[PRAAx]
    geometricValue (qnegative (qmul slope ξ)) ≐ reciprocal (affine slope ξ) ⋏
      lower (qsub (qnegative (qmul slope ξ)) qone) one B := by
  let w := qmul slope ξ
  let z := qnegative w
  let d := affine slope ξ
  let v := qsub z qone
  let c := reciprocal v
  let b : PTm n := qnegative qone
  have regular : Γ ⊢[PRAAx] qsub qone z ≐ d :=
    qadd_congr (.eqRefl _) (GaussianDeterminantSignTransport.negative_involution w (qmul_canonical _ _))
  have neg : Γ ⊢[PRAAx] qnegative v ≐ d := (reverse_difference z qone).eqSymm.eqTrans regular
  have square := (GaussianRationalProductWitness.qnormSq_congr neg).eqSymm.eqTrans
    (GaussianRationalRelativeTwoTerm.norm_negative (Γ := Γ) v)
  have hneg : Γ ⊢[PRAAx] lower v one B :=
    RationalArgmin.rationalLE_congr (.eqRefl _) square hpos
  have inv := reciprocal_identity_of_lower v one B (le_refl one) hB hneg
  have target := reciprocal_identity_of_lower d one B (le_refl one) hB hpos
  have unneg : Γ ⊢[PRAAx] qmul v (qmul c b) ≐ b :=
    (qmul_associative _ _ _).eqSymm.eqTrans
      ((qmul_congr inv (.eqRefl _)).eqTrans (GaussianEulerBetaProductPascal.one_left b (qnegative_canonical _)))
  have left : Γ ⊢[PRAAx] qmul d (qmul c b) ≐ qone :=
    (qmul_congr neg.eqSymm (.eqRefl _)).eqTrans
      ((GaussianInverseBinomialRows.negative_product v _).eqSymm.eqTrans
        ((GaussianInverseBinomialRows.negative_congr unneg).eqTrans
          (GaussianDeterminantSignTransport.negative_involution qone qone_canonical)))
  have read : Γ ⊢[PRAAx] qsub qzero qone ≐ b :=
    GaussianRationalSyntheticDivision.qzero_add b (qnegative_canonical _)
  refine .andI ?_ hneg
  exact (qmul_congr (.eqRefl c) read).eqTrans
    (GaussianEulerBetaProductPascal.inverse_unique d _ _ (qmul_canonical _ _)
      (reciprocal_canonical _) left target)

/-- One stored geometric derivative differs from the exact affine logarithmic
derivative by at most M ((M-1)/M)^d on the smaller query disk. -/
theorem factor_tail (slope d ξ M : PTm n) (hM : Γ ⊢[PRAAx] le two M)
    (hs : Γ ⊢[PRAAx] bounded slope one one) (hξ : Γ ⊢[PRAAx] bounded ξ (pred M) M) :
    Γ ⊢[PRAAx] distanceBounded (factorTerm slope d ξ) (exactFactor slope ξ)
      (M*pw (pred M) d) (pw M d) := by
  let w := qmul slope ξ
  let z := qnegative w
  let v := qsub z qone
  have hpos : Γ ⊢[PRAAx] le one M := le_trans (Common.one_le_succ _) hM
  have lowerAff := GaussianRationalLowerBounds.lower_congr
    (qadd_congr (.eqRefl _) (qmul_commutative ξ slope)) (.eqRefl _) (.eqRefl _)
    (CountedDiskMercatorRadialStep.affine_lower ξ slope M hM hξ hs)
  have geometric := geometric_affine slope ξ M hpos lowerAff
  have powerDen := BlockChain.one_le_pw' hpos d
  have wz : Γ ⊢[PRAAx] bounded z (pred M) M :=
    bounded_negative w _ _ hpos
      (bound_congr (.eqRefl _) (one_mul _) (.eqRefl _) (bounded_product_one_left hpos hs hξ))
  have tail : Γ ⊢[PRAAx] bounded (qsub (powerSum z d) (geometricValue z))
      (M*pw (pred M) d) (pw M d) :=
    bound_congr (geometric_error_identity z d M hpos geometric.andE₂).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_product_one_left powerDen (inverse_bound v one M (le_refl one) hpos geometric.andE₂)
        (bounded_power z (pred M) M d hpos wz))
  have product := bound_congr (.eqRefl _) (one_mul _) (.eqRefl _) (bounded_product_one_left powerDen hs tail)
  have distribute := GaussianRationalRoundedPower.multiplication_difference (Γ := Γ) slope (powerSum z d) (geometricValue z)
  exact distance_congr (.eqRefl _) (qmul_congr (.eqRefl _) geometric.andE₁) (.eqRefl _) (.eqRefl _)
    (bound_congr distribute.eqSymm (.eqRefl _) (.eqRefl _) product)

def exactBody : PTm 2 := exactFactor (entry (fstT (var 1)) (var 0)) (sndT (var 1))

theorem exact_at (S ξ i : PTm n) : Γ ⊢[PRAAx]
    inst2 exactBody i (pairT S ξ) ≐ exactFactor (entry S i) ξ := by
  simp only [exactBody, inst2, subst_exactFactor, subst_entry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ipra_congr (exactFactor (entry (var 0) (var 1)) (var 2) : PTm 3)
    with [fst_pair _ _, .eqRefl i, snd_pair _ _]

def exactSum (S N ξ : PTm n) : PTm n := sum exactBody N (pairT S ξ)

/-- At query radius (M-1)/M, the derivative of the original combined
Mercator table differs from the sum of its exact affine logarithmic
derivatives by at most N M ((M-1)/M)^d. -/
theorem polynomial_tail (S N d ξ L M : PTm n) (hL : Γ ⊢[PRAAx] le one L)
    (hM : Γ ⊢[PRAAx] le two M) (hS : Γ ⊢[PRAAx] slopesBounded S N L)
    (hξ : Γ ⊢[PRAAx] bounded ξ (pred M) M) :
    Γ ⊢[PRAAx] distanceBounded (derivative (polynomial S N d) d ξ) (exactSum S N ξ)
      (N*(M*pw (pred M) d)) (pw M d) := by
  have rows : Γ ⊢[PRAAx] termsDistance factorBody exactBody N (seriesData S d ξ) (pairT S ξ)
      (M*pw (pred M) d) (pw M d) := by
    refine .allI (.impI ?_)
    let j : PTm (n+1) := var 0
    let Δ := lt j (Syn.shift N) :: Γ.map Fm.shift
    let A := Syn.shift S
    let D := Syn.shift d
    let Z := Syn.shift ξ
    let H := Syn.shift M
    let K := Syn.shift L
    have pos : Δ ⊢[PRAAx] le one K := by
      simpa only [Δ, K, Syn.shift, j, Fm.shift, subst_le, PTm.subst_succ, PTm.subst_zero] using hL.shift.wk
    have radius : Δ ⊢[PRAAx] le two H := by
      simpa only [Δ, H, Syn.shift, j, Fm.shift, subst_le, PTm.subst_succ, PTm.subst_zero] using hM.shift.wk
    have query : Δ ⊢[PRAAx] bounded Z (pred H) H := by
      simpa only [Δ, Z, H, Syn.shift, j, Fm.shift, subst_bounded, PTm.subst_pred] using hξ.shift.wk
    have strict : Δ ⊢[PRAAx] bounded (entry A j) (pred K) K := hS.allOpen.wk.impE Prf.hyp0
    have small : Δ ⊢[PRAAx] le (pred K*one) (one*K) :=
      le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm
        (le_congr (.eqRefl _) (Common.pos_of_one_le pos).eqSymm (le_succ_self _))
    have unitSlope := GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ pos (le_refl one) small strict
    have point := factor_tail (entry A j) D Z H radius unitSlope query
    simpa only [j, Δ, A, D, Z, H, Syn.shift, subst_seriesData, subst_pairT, PTm.subst_pred, pw, subst_ap2,
      PTm.subst_mul] using
      distance_congr (factor_at A D Z j).eqSymm (exact_at A Z j).eqSymm (.eqRefl _) (.eqRefl _) point
  have powerDen := BlockChain.one_le_pw' (le_trans (Common.one_le_succ _) hM) d
  exact distance_congr (derivative_polynomial (Γ := Γ) S N d ξ).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (sum_distance factorBody exactBody N _ _ _ _ powerDen rows)

private theorem degree_covers_count (N D B : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le (num 380*N) (CountedDiskMercatorDeficit.degree N D B) := by
  let C := CountedDiskAffineNormMargin.observationClock B
  let R := GaussianRootSchedule.binaryLength N
  let T := GaussianRootSchedule.binaryLength (num 25+num 10*N)
  let E := D+((C+num 4+R)+T)
  change Γ ⊢[PRAAx] le _ (D*pw two E)
  have clock : Γ ⊢[PRAAx] le (num 512) C :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num 512) (Common.one_le_succ B))
  have enough : Γ ⊢[PRAAx] le (num 9+R) E := by
    have pad : Γ ⊢[PRAAx] le (num 9) (C+num 4) :=
      le_trans (le_trans (by ipra_le 503) clock) (le_add_right _ _)
    exact le_trans (add_le_add₂ pad (le_refl R))
      (le_trans (le_add_right (C+num 4+R) T) (le_add_left ((C+num 4+R)+T) D))
  have start : Γ ⊢[PRAAx] le (num 380*N) (N*pw two (num 9)) :=
    le_congr (.eqRefl _) ((mul_comm _ _).eqTrans (congrMul (.eqRefl N) (pw_numeral 2 9).eqSymm))
      (mul_le_mul_right N (by ipra_le 132))
  have cover := GaussianRootAdequacySchedule.binary_power_budget (Γ := Γ) N (num 9)
  have full : Γ ⊢[PRAAx] le (pw two E) (D*pw two E) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (pw two E) hD)
  exact le_trans start (le_trans cover (le_trans (pw_le_pw_exp (Common.one_le_succ _) enough) full))

private theorem paid_radius_twenty (N d : PTm n) (hd : Γ ⊢[PRAAx] le (num 380*N) d) :
    Γ ⊢[PRAAx] le (N*(num 20*pw (pred (num 20)) d)) (pw (num 20) d) := by
  let A : PTm n := num 19
  let K := A+d
  let T := pw (num 20) d
  let U := pw A d
  have tail : Γ ⊢[PRAAx] le (U*K) (A*T) := by
    have geo := GaussianRationalGeometricPowerTail.finite (Γ := Γ) A one d
    change Γ ⊢[PRAAx] le (U*(A+d*one)) (A*pw (A+one) d) at geo
    exact le_congr (congrMul (.eqRefl _) (congrAdd (.eqRefl _) (Common.mul_one_right _)))
      (congrMul (.eqRefl _) (congrAp2 powF (.eqRefl d) (by unfold A; ipra_ring))) geo
  have cap : Γ ⊢[PRAAx] le ((N*num 20)*A) K :=
    le_congr (by unfold A; ipra_ring) (.eqRefl _) (le_trans hd (le_add_left d A))
  have paid : Γ ⊢[PRAAx] le (K*(N*(num 20*U))) (K*T) :=
    le_congr (by ipra_ring) (.eqRefl _)
      (le_trans (mul_le_mul_left (N*num 20) tail)
        (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right T cap)))
  have pos : Γ ⊢[PRAAx] le one K :=
    le_trans (Common.one_le_succ _) (le_add_right A d)
  have result := Common.mul_cancel_le pos paid
  exact le_congr (congrMul (.eqRefl _) (congrMul (.eqRefl _)
    (congrAp2 powF (.eqRefl d) (pred_succ (num 19)).eqSymm))) (.eqRefl _) result

/-- The existing deficit cutoff pays one unit for the full geometric
derivative tail throughout either contour's 19/20 query disk. -/
theorem paid_deficit_degree_tail (S N D B ξ : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hS : Γ ⊢[PRAAx] slopesBounded S N D) (hξ : Γ ⊢[PRAAx] bounded ξ (num 19) (num 20)) :
    Γ ⊢[PRAAx] distanceBounded (derivative (CountedDiskMercatorDeficit.logBuffer S N D B)
      (CountedDiskMercatorDeficit.degree N D B) ξ) (exactSum S N ξ) one one := by
  let d := CountedDiskMercatorDeficit.degree N D B
  have h20 : Γ ⊢[PRAAx] le two (num 20) := by ipra_le 18
  have pos := le_trans (Common.one_le_succ _) h20
  have hq : Γ ⊢[PRAAx] bounded ξ (pred (num 20)) (num 20) :=
    bound_congr (.eqRefl _) (pred_succ (num 19)).eqSymm (.eqRefl _) hξ
  exact GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ _ _
    (BlockChain.one_le_pw' pos d) (le_refl one)
    (le_congr (Common.mul_one_right _).eqSymm (one_mul _).eqSymm
      (paid_radius_twenty N d (degree_covers_count N D B hD)))
    (polynomial_tail S N d ξ D (num 20) hD h20 hS hq)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorDerivativeTail
