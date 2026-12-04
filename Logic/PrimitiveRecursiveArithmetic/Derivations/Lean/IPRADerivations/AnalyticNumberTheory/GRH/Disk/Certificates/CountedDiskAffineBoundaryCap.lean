import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskAffineNormMargin

/-! # A circular Mercator cap from a bound on the literal affine product -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskAffineBoundaryCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (bounded)
open GaussianRationalLowerBounds (lower norm_positive)
open RationalArithmetic (add multiply)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalAlgebra (add_congr add_commutative add_associative multiply_associative multiply_add)
open RationalValueBounds (radius_congr upper_of_radius)
open RationalConvexEndpointBudget (order_of_upper)
open GaussianRationalSyntheticBounds (add_monotone)
open CountedDiskMercatorSchedule (slopes denominator outsideRoots)
open CountedDiskMercatorNormalization (affineProduct)
open CountedDiskMercatorSum (seriesSum)
open CountedDiskMercatorLogCell (realTwice)
open CountedDiskMercatorRadialTelescope (logSample)
open CountedDiskDyadicLog (logTwo scaled same_fraction_add)
open CountedDiskDyadicLogMargin (upper_log)
open CountedDiskAffineLogHarnack (baseDegree logDegree logPrecision logStage boundaryCap twice real_twice_at)
open CountedDiskAffineNormMargin (observationClock normExponent circularCap fraction_order fraction_mul fraction_sign
  scale_fraction scale_mul log_precision_later log_stage_later finite_norm_margin)
open CountedDiskMercatorLogStep (normNum)
open CountedDiskPoissonKernelMean (meanDepth meanOrbitPrecision query)
open CountedDiskPoissonComparison (circleBound)
open CountedDiskPoissonGeometricError (samples sampleCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem half_twice (x : PTm n) (hx : Γ ⊢[PRAAx] RationalNormalForm.wellFormed x) :
    Γ ⊢[PRAAx] multiply (fraction one two) (twice x) ≐ x := by
  have h2 : Γ ⊢[PRAAx] le one (two : PTm n) := Common.one_le_succ one
  have eq : Γ ⊢[PRAAx] fraction two two ≐ fraction one one := by
    apply RationalFiniteSum.canonical_equal _ _ _ _ _ _
      (RationalNormalForm.normalize_well_formed _ _ h2)
      (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
      (fraction_represents two two h2)
      (fraction_represents one one (le_refl one))
      h2 (le_refl one)
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_ofNat]
    ipra_simps
    ring
  have h : Γ ⊢[PRAAx] multiply (fraction one two) (fraction two one) ≐ fraction one one :=
    (fraction_mul one two two one h2 (le_refl one)).eqTrans
      ((RationalNonnegativePowers.fraction_congr (one_mul _) (Common.mul_one_right _)).eqTrans eq)
  exact (multiply_associative (fraction one two) (fraction two one) x).eqSymm.eqTrans
    ((RationalAlgebra.multiply_congr h (.eqRefl _)).eqTrans
      ((RationalAlgebra.multiply_commutative _ _).eqTrans (RationalSumConstants.multiply_one_right x hx)))

private theorem observation_error (N D B : PTm n) :
    let k := observationClock B
    let p := logStage N D k
    Γ ⊢[PRAAx] rationalLE
      (add (fraction (num 4+two*(B+B)) (unit p)) (fraction one (unit (logPrecision N k))))
      (fraction two (num 64)) := by
  let k := observationClock B
  let J := logPrecision N k
  let p := logStage N D k
  let V := unit k
  let E := num 4+two*(B+B)
  have hV := unit_positive (Γ := Γ) k
  have hJ := unit_positive (Γ := Γ) J
  have hp := unit_positive (Γ := Γ) p
  have smallJ : Γ ⊢[PRAAx] le V (unit J) :=
    pw_le_pw_exp (Common.one_le_succ one) (log_precision_later N k)
  have smallp : Γ ⊢[PRAAx] le V (unit p) :=
    pw_le_pw_exp (Common.one_le_succ one) (le_trans (log_precision_later N k) (log_stage_later N D k))
  have first := fraction_order E E (unit p) V hp hV (mul_le_mul_left E smallp)
  have second := fraction_order one one (unit J) V hJ hV
    (le_congr (one_mul _).eqSymm (one_mul _).eqSymm smallJ)
  have total := rationalLE_congr (.eqRefl _) (same_fraction_add E one V hV) (add_monotone _ _ _ _ first second)
  have paid : Γ ⊢[PRAAx] le ((E+one)*num 64) k :=
    le_of_eq_add (d := num 256*B+num 192) (by dsimp only [E,k,observationClock]; ipra_ring)
  have budget := le_trans paid
    (le_trans (le_succ_self k) (le_trans (RationalClosure.succ_le_two_pow k)
      (le_congr (one_mul _ ) (.eqRefl _) (mul_le_mul_right V (Common.one_le_succ one)))))
  exact transitive total (fraction_order _ _ _ _ hV (Common.one_le_succ _) budget)

/-- A dyadic norm bound on an affine product pays the circular logarithm
cap at the same point and the same common clock. -/
theorem pointwise_series_cap (S N D B z : PTm n)
    (hD2 : Γ ⊢[PRAAx] le two D)
    (hS : Γ ⊢[PRAAx] CountedDiskMercatorSum.slopesBounded S N D)
    (hz : Γ ⊢[PRAAx] bounded z one one)
    (hb : Γ ⊢[PRAAx] bounded (CountedDiskAffineLogFold.product S N z) (pw two B) one) :
    let k := observationClock B
    let p := logStage N D k
    Γ ⊢[PRAAx] rationalLE (fstT (seriesSum S N (logDegree N D k) z)) (circularCap p B) := by
  let k := observationClock B
  let J := logPrecision N k
  let p := logStage N D k
  let q := CountedDiskAffineLogFold.product S N z
  let y := logSample p q
  let t := seriesSum S N (logDegree N D k) z
  let C := circularCap p B
  let L := scaled (B+B) (logTwo p)
  let e := fraction (num 4+two*(B+B)) (unit p)
  let e' := fraction one (unit J)
  have hD : Γ ⊢[PRAAx] le one D := le_trans Common.one_le_two hD2
  have low := (CountedDiskAffineLogFold.fold_log S N D p z hD2 hz hS).andE₁
  have hn : Γ ⊢[PRAAx] le one (normNum q) := norm_positive q one (pw D N) (le_refl _) (pw_one_le hD N) low
  have log_upper : Γ ⊢[PRAAx] rationalLE (fstT y) (add L e) := upper_log q p B hn hb
  let K := CountedDiskMercatorLogFold.factorPrecision N J
  have paid : Γ ⊢[PRAAx] GaussianRationalMetric.distanceBounded y (realTwice t) one (unit J) :=
    GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ _ _ (unit_positive K) (unit_positive J)
      (le_congr (.eqRefl _) (one_mul _).eqSymm
        (GaussianRootAdequacySchedule.binary_power_budget (num 25+num 10*N) J))
      (CountedDiskMercatorLogFold.product_log_series S N D K z hD2 hz hS)
  have r := GaussianNamedPositiveExponentialOrder.scalar_coordinate_distance (realTwice t) y one (unit J)
    (unit_positive J) (GaussianRationalDistanceOrder.distance_symmetric y (realTwice t) one (unit J)
      (unit_positive J) paid)
  have rad := radius_congr (real_twice_at t) (.eqRefl _) (.eqRefl _) (.eqRefl _) r
  have log_link : Γ ⊢[PRAAx] rationalLE (twice (fstT t)) (add (fstT y) e') :=
    order_of_upper _ _ _ _ (unit_positive J) (upper_of_radius _ _ _ _ rad)
  have error_read : Γ ⊢[PRAAx] twice C ≐ add L (fraction two (num 64)) :=
    (multiply_add _ _ _).eqTrans
      (add_congr ((scale_mul two B (logTwo p)).eqTrans
        (RationalAlgebra.multiply_congr (RationalNonnegativePowers.fraction_congr (by ipra_ring) (.eqRefl _)) (.eqRefl _)))
        ((scale_fraction two one (num 64) (Common.one_le_succ _)).eqTrans
          (RationalNonnegativePowers.fraction_congr (Common.mul_one_right _) (.eqRefl _))))
  have rescale : Γ ⊢[PRAAx] rationalLE (twice (fstT t)) (twice C) :=
    transitive log_link (transitive
      (rationalLE_congr (.eqRefl _) (add_associative L e e') (add_monotone _ _ _ _ log_upper (reflexive _)))
      (rationalLE_congr (.eqRefl _) error_read.eqSymm
        (add_monotone _ _ _ _ (reflexive _) (observation_error N D B))))
  have hcanon : Γ ⊢[PRAAx] RationalNormalForm.wellFormed (fstT t) :=
    (GaussianRationalFiniteSum.sum_canonical (Γ := Γ) CountedDiskMercatorSum.seriesBody N
      (CountedDiskMercatorSum.seriesData S (logDegree N D k) z)).andE₂.andE₁
  exact rationalLE_congr (half_twice _ hcanon) (half_twice C (RationalArithmetic.add_guard _ _))
    (RationalArithmetic.multiply_monotone (fraction one two) _ _ (fraction_sign _ _ (Common.one_le_succ _)) rescale)

/-- The cap also holds for the actual finite Horner coefficient buffer. -/
theorem pointwise_polynomial_cap (S N D B z : PTm n)
    (hD2 : Γ ⊢[PRAAx] le two D)
    (hS : Γ ⊢[PRAAx] CountedDiskMercatorSum.slopesBounded S N D)
    (hz : Γ ⊢[PRAAx] bounded z one one)
    (hb : Γ ⊢[PRAAx] bounded (CountedDiskAffineLogFold.product S N z) (pw two B) one) :
    let k := observationClock B
    let p := logStage N D k
    let P := CountedDiskMercatorSum.polynomial S N (logDegree N D k)
    Γ ⊢[PRAAx] rationalLE (fstT (GaussianRationalHorner.evaluate P z)) (circularCap p B) :=
  rationalLE_congr
    (congrFst (CountedDiskMercatorSum.polynomial_evaluation S N (logDegree N D (observationClock B)) z).andE₂).eqSymm
    (.eqRefl _) (pointwise_series_cap S N D B z hD2 hS hz hb)

/-- An upper dyadic norm bound on an actual affine product pays the
circular Mercator cap at the same point and the same common clock. -/
theorem pointwise_cap (R U B z : PTm n)
    (hR : Γ ⊢[PRAAx] CountedDiskBlaschkeCount.rootRadii R (length R))
    (hU : Γ ⊢[PRAAx] outsideRoots U) (hz : Γ ⊢[PRAAx] bounded z one one)
    (hb : Γ ⊢[PRAAx] bounded (affineProduct R U z) (pw two B) one) :
    let N := length R+length U
    let D := denominator U
    let k := observationClock B
    let p := logStage N D k
    Γ ⊢[PRAAx] rationalLE
      (fstT (seriesSum (slopes R U) N (logDegree N D k) z)) (circularCap p B) := by
  let N := length R+length U
  let D := denominator U
  let S := slopes R U
  have hD : Γ ⊢[PRAAx] le two D :=
    le_trans (show Γ ⊢[PRAAx] le two (num 225) by ipra_le 223) (le_add_right _ _)
  exact pointwise_series_cap S N D B z hD (CountedDiskMercatorSchedule.slopes_bounded R U hR hU) hz hb

def boundedRows (R U Z m B : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift m) ⟶ bounded
    (affineProduct (Syn.shift R) (Syn.shift U) (entry (Syn.shift Z) (var 0)))
    (pw two (Syn.shift B)) one)

def circleData (R U B : PTm n) : PTm n × PTm n :=
  let S := slopes R U
  let N := length R+length U
  let D := denominator U
  let k := observationClock B
  let d := baseDegree N D k
  let P := CountedDiskMercatorSum.polynomial S N d
  let p := CountedDiskPoissonPolynomialError.precision P d (k+num 4)
  let a := meanDepth d p
  let T := meanOrbitPrecision d p
  (samples a T, sampleCount a)

def boundaryNormCap (R U B : PTm n) : Fm PTm n :=
  boundedRows R U (circleData R U B).1 (circleData R U B).2 B

/-- The actual unit-circle product norm cap gives the required finite
Harnack cap on all nodes of the original dyadic orbit. -/
theorem boundary_cap (R U B : PTm n)
    (hR : Γ ⊢[PRAAx] CountedDiskBlaschkeCount.rootRadii R (length R))
    (hU : Γ ⊢[PRAAx] outsideRoots U) (hc : Γ ⊢[PRAAx] boundaryNormCap R U B) :
    let N := length R+length U
    let k := observationClock B
    let p := logStage N (denominator U) k
    Γ ⊢[PRAAx] boundaryCap R U k (circularCap p B) := by
  let S := slopes R U
  let N := length R+length U
  let D := denominator U
  let k := observationClock B
  let d := baseDegree N D k
  let P := CountedDiskMercatorSum.polynomial S N d
  let p := CountedDiskPoissonPolynomialError.precision P d (k+num 4)
  let a := meanDepth d p
  let T := meanOrbitPrecision d p
  let Z := samples a T
  let m := sampleCount a
  let Δ := lt (var 0) (Syn.shift m) :: Γ.map Fm.shift
  let z := entry (Syn.shift Z) (var 0)
  let r := Syn.shift R
  let u := Syn.shift U
  let b := Syn.shift B
  refine .allI (.impI ?_)
  have in_row : Δ ⊢[PRAAx] lt (var 0) (sampleCount (Syn.shift a)) := by
    simpa only [Δ,m,Syn.shift,CountedDiskPoissonGeometricError.subst_sampleCount] using (Prf.hyp0 : Δ ⊢[PRAAx] _)
  have row := CountedDiskRationalOrbitRows.orbit_entry_unit (Γ := Δ) _ _ (var 0) in_row
    (GaussianRationalDyadicOrbit.rotation_unit (Syn.shift a) (Syn.shift T))
  have hz : Δ ⊢[PRAAx] bounded z one one := by
    apply GaussianRationalPowerAlgebra.unit_bounded
    have norm : Δ ⊢[PRAAx] GaussianRationalMetric.qnormSq
        (entry (samples (Syn.shift a) (Syn.shift T)) (var 0)) ≐ fraction one one := row.andE₂
    simpa only [z,Z,Syn.shift,CountedDiskPoissonGeometricError.subst_samples] using norm
  have HR : Δ ⊢[PRAAx] CountedDiskBlaschkeCount.rootRadii r (length r) := by
    simpa [Δ,r,Fm.shift,Syn.shift] using hR.shift.wk
  have HU : Δ ⊢[PRAAx] outsideRoots u := by
    simpa [Δ,u,Fm.shift,Syn.shift] using hU.shift.wk
  have caps : Γ ⊢[PRAAx] boundedRows R U Z m B := hc
  have hbound : Δ ⊢[PRAAx] bounded (affineProduct r u z) (pw two b) one :=
    caps.allOpen.wk.impE Prf.hyp0
  change Δ ⊢[PRAAx] rationalLE
    (fstT (seriesSum (Syn.shift S) (Syn.shift N) (Syn.shift (logDegree N D k)) z))
    (Syn.shift (circularCap (logStage N D k) B))
  simpa only [r,u,b,S,N,D,k,Syn.shift,PTm.subst_add,
    LeanProofs.IPRA.Foundations.SequenceComposition.subst_length,
    CountedDiskAffineLogHarnack.subst_logDegree,CountedDiskAffineLogHarnack.subst_logStage,
    CountedDiskMercatorSchedule.subst_slopes,CountedDiskMercatorSchedule.subst_denominator,
    CountedDiskAffineNormMargin.subst_observationClock,CountedDiskAffineNormMargin.subst_circularCap] using
    pointwise_cap r u b z HR HU hz hbound

/-- A bound on the original finite orbit gives a nonzero margin at the
query of the counted affine product. -/
theorem norm_cap_to_affine_lower (R U B v : PTm n)
    (hR : Γ ⊢[PRAAx] CountedDiskBlaschkeCount.rootRadii R (length R))
    (hU : Γ ⊢[PRAAx] outsideRoots U) (hv : Γ ⊢[PRAAx] bounded v (num 12) one)
    (hc : Γ ⊢[PRAAx] boundaryNormCap R U B) :
    Γ ⊢[PRAAx] lower (affineProduct R U (query v)) one (pw two (normExponent B)) :=
  finite_norm_margin R U B v hR hU hv (boundary_cap R U B hR hU hc)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskAffineBoundaryCap
