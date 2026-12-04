import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalReportCharge
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskDyadicLog
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskAffineNormMargin

/-! Pay the actual finite dyadic logarithm observations by the original
rounded harmonic report charge on every positive bin. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftExactLogCharge

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianPositiveRationalLogarithm (source sample)
open GaussianHarmonicLogarithmName (clock)
open RationalHarmonicInterval (interval)
open RationalArithmetic (add multiply multiply_monotone)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalValueBounds (radius_congr upper_of_radius)
open RationalConvexEndpointBudget (order_of_upper)
open CountedDiskDyadicLog (logTwo scaled dyadic_lower logTwo_lower logTwo_sign same_fraction_add)
open CountedDiskAffineNormMargin (circularCap fraction_mul fraction_order fraction_sign scale_fraction)
open RetainedHorizontalReportCharge (chargeArgument charge_argument_at_least denominator upperNumerator
  refined_harmonic_le_rounded_charge)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem harmonic_mesh_at_sixteen (p : PTm n) :
    Γ ⊢[PRAAx] GammaEulerConstantName.mesh (clock p) ≐ unit (p+num 7)*num 16 := by
  have read : Γ ⊢[PRAAx] GammaEulerConstantName.unit (clock p) ≐ unit (p+num 7)*num 4 :=
    (congrAp2 powF (by dsimp only [clock]; ipra_ring) (.eqRefl two)).eqTrans
      ((pw_add two (p+num 7) two).eqTrans (congrMul (.eqRefl _) (pw_numeral 2 2)))
  change Γ ⊢[PRAAx] num 4*GammaEulerConstantName.unit (clock p) ≐ unit (p+num 7)*num 16
  exact (congrMul (.eqRefl _) read).eqTrans (by ipra_ring)

/-- At the exact logarithm clock, the sampled cost of a dyadic power
below the source argument fits the original rounded report charge plus
the two explicitly paid finite-sample errors. -/
theorem dyadic_log_le_original_charge (q J p r : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hr : Γ ⊢[PRAAx] le (pw two r) (chargeArgument q J)) :
    let P : PTm n := num 16
    let V := succ (quo (P*upperNumerator q J P) (denominator q J P))
    Γ ⊢[PRAAx] rationalLE (scaled r (logTwo p))
      (add (fraction V P) (fraction (num 6+two*r) (unit p))) := by
  intro P V
  let X := chargeArgument q J
  let x := sample p X one
  let y := GaussianHarmonicLogarithmName.sample p X one
  let U := unit p
  let M := unit (p+num 7)
  let Q := GammaEulerConstantName.mesh (clock p)
  let I := interval X one (M*P)
  have hU := unit_positive (Γ := Γ) p
  have hs : Γ ⊢[PRAAx] source X one :=
    .andI (le_trans (Common.one_le_succ (num 102399)) (charge_argument_at_least q J hq)) (le_refl one)
  have powFit : Γ ⊢[PRAAx] le (one*pw two r) X := le_congr (one_mul _).eqSymm (.eqRefl _) hr
  have dyadic := dyadic_lower p X one r hs powFit
  have hxy : Γ ⊢[PRAAx] distanceBounded x y two U :=
    distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hU hU) hU
      (le_of_eq_add (d := zero) (by ipra_ring)) (GaussianHarmonicLogarithmName.independent_original p p X one hs)
  have readMesh : Γ ⊢[PRAAx] interval X one Q ≐ I := by
    ipra_congr (interval (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl X,.eqRefl one,harmonic_mesh_at_sixteen p] using [RationalHarmonicInterval.subst_interval]
  have readY : Γ ⊢[PRAAx] fstT y ≐ I :=
    (congrFst (GaussianHarmonicLogarithmName.sample_at p X one)).eqTrans
      ((fst_pair _ _).eqTrans ((RationalNormalForm.normalize_fixed_point _
        (RationalHarmonicInterval.common_canonical X one Q (RationalHarmonicInterval.horizon X one Q))).eqTrans readMesh))
  have scalar := GaussianNamedPositiveExponentialOrder.scalar_coordinate_distance x y two U hU hxy
  have actual : Γ ⊢[PRAAx] rationalLE (fstT x) (add I (fraction two U)) :=
    order_of_upper _ _ _ _ hU
      (upper_of_radius _ _ _ _ (radius_congr (.eqRefl _) readY (.eqRefl _) (.eqRefl _) scalar))
  have bound : Γ ⊢[PRAAx] rationalLE I (fraction V P) :=
    refined_harmonic_le_rounded_charge q J M hq (unit_positive (p+num 7))
  have joined : Γ ⊢[PRAAx] rationalLE (fstT x) (add (fraction V P) (fraction two U)) :=
    transitive actual (add_monotone _ _ _ _ bound (reflexive _))
  have total := add_monotone _ _ _ _ joined (reflexive (fraction (num 4+two*r) U))
  have pack : Γ ⊢[PRAAx] add (add (fraction V P) (fraction two U)) (fraction (num 4+two*r) U) ≐
      add (fraction V P) (fraction (num 6+two*r) U) :=
    (RationalAlgebra.add_associative _ _ _).eqTrans (RationalAlgebra.add_congr (.eqRefl _)
      ((same_fraction_add _ _ _ hU).eqTrans (RationalNonnegativePowers.fraction_congr (by ipra_ring) (.eqRefl U))))
  exact transitive dyadic (rationalLE_congr (.eqRefl _) pack total)

/-- The source argument is large enough that its minimal dyadic exponent
has a positive predecessor of at least sixteen. -/
theorem source_binary_length_fits (q J : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    let X := chargeArgument q J
    let B := binaryLength X
    Γ ⊢[PRAAx] le (num 17) B ⋏ le (pw two (pred B)) X := by
  intro X B
  have hB : Γ ⊢[PRAAx] le (num 17) B := by
    refine .orE (lt_or_le (num 16) B) .hyp0 ?_
    let Δ := le B (num 16) :: Γ
    have hpow : Δ ⊢[PRAAx] le X (num 65536) :=
      le_trans (binary_length_correct (Γ := Δ) X).andE₁
        (le_congr (.eqRefl _) (pw_numeral 2 16) (pw_le_pw_exp Common.one_le_two (Prf.hyp0 : Δ ⊢[PRAAx] le B (num 16))))
    have impossible := le_trans (charge_argument_at_least q J hq.wk) hpow
    exact .botE _ (le_lt_absurd _ impossible (le_of_eq_add (d := num 36863) (by ipra_ring)))
  have h1 : Γ ⊢[PRAAx] le one B := le_trans (Common.one_le_succ (num 16)) hB
  have pred_lt := Common.pred_lt (Common.pos_of_one_le h1)
  refine .andI hB (.orE (lt_or_le (pw two (pred B)) X) (le_of_lt .hyp0) ?_)
  exact .botE _ ((binary_length_minimal X (pred B) pred_lt).wk.impE .hyp0)

private theorem source_log_error_paid (B p : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hp : Γ ⊢[PRAAx] le (num 512*succ B) p) :
    Γ ⊢[PRAAx] le ((num 6+two*pred B)*num 4096) (unit p) := by
  let r := pred B
  let M := num 256*succ B
  have rLe : Γ ⊢[PRAAx] le r B := le_of_lt (Common.pred_lt (Common.pos_of_one_le hB))
  have defect : Γ ⊢[PRAAx] le (num 6+two*r) (num 8*succ B) :=
    le_trans (add_le_add_left (num 6) (mul_le_mul_left two rLe))
      (le_of_eq_add (d := num 6*B+two) (by ipra_ring))
  have hM : Γ ⊢[PRAAx] le (num 7) M :=
    le_trans (le_of_eq_add (d := num 249) (by ipra_ring))
      (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left (num 256)
        (Common.one_le_succ B)))
  have later : Γ ⊢[PRAAx] le (num 7+M) p :=
    le_trans (le_congr (.eqRefl _) (by dsimp only [M]; ipra_ring) (add_le_add_right M hM)) hp
  have scale := le_trans (le_succ_self M) (RationalClosure.succ_le_two_pow (Γ := Γ) M)
  have read : Γ ⊢[PRAAx] unit (num 7+M) ≐ num 128*unit M :=
    (pw_add two (num 7) M).eqTrans (congrMul (pw_numeral 2 7) (.eqRefl _))
  exact le_trans (mul_le_mul_right (num 4096) defect)
    (le_trans (le_congr (by dsimp only [M]; ipra_ring) read.eqSymm (mul_le_mul_left (num 128) scale))
      (pw_le_pw_exp Common.one_le_two later))

/-- At every paid observer clock, the actual predecessor exponent costs
the native charge plus at most one part in 4096. -/
theorem source_predecessor_log_charge (q J p : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hp : Γ ⊢[PRAAx] le (num 512*succ (binaryLength (chargeArgument q J))) p) :
    let B := binaryLength (chargeArgument q J)
    let P : PTm n := num 16
    let V := succ (quo (P*upperNumerator q J P) (denominator q J P))
    Γ ⊢[PRAAx] rationalLE (scaled (pred B) (logTwo p))
      (add (fraction V P) (fraction one (num 4096))) := by
  intro B P V
  have ready := source_binary_length_fits q J hq
  have hB : Γ ⊢[PRAAx] le one B := le_trans (Common.one_le_succ (num 16)) ready.andE₁
  have hU := unit_positive (Γ := Γ) p
  have h4096 : Γ ⊢[PRAAx] le one (num 4096 : PTm n) := Common.one_le_succ (num 4095)
  let e := num 6+two*pred B
  have budget := dyadic_log_le_original_charge q J p (pred B) hq ready.andE₂
  have err : Γ ⊢[PRAAx] rationalLE (fraction e (unit p)) (fraction one (num 4096)) :=
    GaussianRationalMetric.comparison_of_cleared _ _ _ _ _ _ hU h4096
      (fraction_represents e (unit p) hU) (fraction_represents one (num 4096) h4096)
      (le_congr (mul_comm _ _) (one_mul _).eqSymm (source_log_error_paid B p hB hp))
  exact transitive budget (add_monotone _ _ _ _ (reflexive _) err)

private theorem fraction_refine (a d k : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] fraction a d ≐ fraction (k*a) (k*d) := by
  have h := positive_product _ _ hk hd
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _
    (RationalNormalForm.normalize_well_formed _ _ hd) (RationalNormalForm.normalize_well_formed _ _ h)
    (fraction_represents a d hd) (fraction_represents _ _ h) hd h
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat]
  ipra_simps
  ring

private theorem round_charge_read (V : PTm n) :
    Γ ⊢[PRAAx] add (fraction V (num 16)) (fraction one (num 4096)) ≐
      fraction (num 256*V+one) (num 4096) := by
  have h16 : Γ ⊢[PRAAx] le one (num 16 : PTm n) := Common.one_le_succ (num 15)
  have h4096 : Γ ⊢[PRAAx] le one (num 4096 : PTm n) := Common.one_le_succ (num 4095)
  have e : Γ ⊢[PRAAx] fraction V (num 16) ≐ fraction (num 256*V) (num 4096) :=
    (fraction_refine V (num 16) (num 256) h16 (Common.one_le_succ (num 255))).eqTrans
    (RationalNonnegativePowers.fraction_congr (.eqRefl _) (by ipra_ring))
  exact (RationalAlgebra.add_congr e (.eqRefl _)).eqTrans (same_fraction_add _ _ _ h4096)

/-- The exact harmonic report budget has at least eight units of mass,
and the actual circular deficit charge fits the tighter rational bound. -/
theorem source_circular_charge_bound (q J p : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hp : Γ ⊢[PRAAx] le (num 512*succ (binaryLength (chargeArgument q J))) p) :
    let B := binaryLength (chargeArgument q J)
    let P : PTm n := num 16
    let V := succ (quo (P*upperNumerator q J P) (denominator q J P))
    Γ ⊢[PRAAx] le (num 128) V ⋏ rationalLE (circularCap p B)
      (fraction (num 4352*V+num 1041) (num 65536)) := by
  intro B P V
  let r := pred B
  let L := logTwo p
  let T := num 256*V+one
  let W : PTm n := num 4096
  let E : PTm n := num 65536
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_succ (num 15)
  have hW : Γ ⊢[PRAAx] le one W := Common.one_le_succ (num 4095)
  have hE : Γ ⊢[PRAAx] le one E := Common.one_le_succ (num 65535)
  have h64 : Γ ⊢[PRAAx] le one (num 64 : PTm n) := Common.one_le_succ (num 63)
  have B17 := (source_binary_length_fits q J hq).andE₁
  have hB : Γ ⊢[PRAAx] le one B := le_trans (Common.one_le_succ (num 16)) B17
  have Br : Γ ⊢[PRAAx] B ≐ succ r := Common.pos_of_one_le hB
  have r16 : Γ ⊢[PRAAx] le (num 16) r := Order.le_of_lt_succ (le_congr (.eqRefl _) Br B17)
  have right : Γ ⊢[PRAAx] rationalLE (scaled r L) (fraction T W) :=
    rationalLE_congr (.eqRefl _) (round_charge_read V) (source_predecessor_log_charge q J p hq hp)
  have rLow : Γ ⊢[PRAAx] rationalLE (fraction r two) (scaled r L) :=
    rationalLE_congr ((scale_fraction r one two (Common.one_le_succ one)).eqTrans
        (RationalNonnegativePowers.fraction_congr (Common.mul_one_right _) (.eqRefl _)))
      (.eqRefl _) (multiply_monotone (fraction r one) _ _ (fraction_sign r one (le_refl _)) (logTwo_lower p))
  have lowEight : Γ ⊢[PRAAx] rationalLE (fraction (num 8) one) (fraction r two) :=
    fraction_order (num 8) r one two (le_refl _) (Common.one_le_succ one)
      (le_congr (by ipra_ring) (Common.mul_one_right _).eqSymm r16)
  have arith := GaussianRationalMetric.comparison_to_cleared _ _ _ _ _ _
    (fraction_represents (num 8) one (le_refl _)) (fraction_represents T W hW)
    (transitive lowEight (transitive rLow right))
  have bound : Γ ⊢[PRAAx] le (num 32768) T :=
    le_congr (by dsimp only [W]; ipra_ring) (Common.mul_one_right _) arith
  have V128 : Γ ⊢[PRAAx] le (num 128) V := by
    refine .orE (lt_or_le (num 127) V) .hyp0 ?_
    let Δ := le V (num 127) :: Γ
    have bad : Δ ⊢[PRAAx] le (num 32768) (num 32513) :=
      le_trans bound.wk (le_congr (.eqRefl _) (by ipra_ring)
        (add_le_add_right one (mul_le_mul_left (num 256) (Prf.hyp0 : Δ ⊢[PRAAx] le V (num 127)))))
    exact .botE _ (le_lt_absurd _ bad (le_of_eq_add (d := num 254) (by ipra_ring)))
  have ration : Γ ⊢[PRAAx] le (B*P) (num 17*r) := by
    have left : Γ ⊢[PRAAx] B*P ≐ num 16*r+num 16 :=
      (congrMul Br (.eqRefl _)).eqTrans (by dsimp only [P]; ipra_ring)
    have middle := add_le_add_left (num 16*r) r16
    exact le_congr left.eqSymm (show Γ ⊢[PRAAx] num 16*r+r ≐ num 17*r by ipra_ring) middle
  let d := fraction (num 17) P
  have split : Γ ⊢[PRAAx] multiply d (scaled r L) ≐ multiply (fraction (num 17*r) P) L :=
    (RationalAlgebra.multiply_associative _ _ _).eqSymm.eqTrans
      (RationalAlgebra.multiply_congr ((fraction_mul (num 17) r P one hP (le_refl _)).eqTrans
        (RationalNonnegativePowers.fraction_congr (.eqRefl _) (Common.mul_one_right _))) (.eqRefl _))
  have start : Γ ⊢[PRAAx] rationalLE (scaled B L) (multiply d (scaled r L)) :=
    rationalLE_congr (RationalAlgebra.multiply_commutative _ _) ((RationalAlgebra.multiply_commutative _ _).eqTrans split.eqSymm)
      (multiply_monotone L _ _ (logTwo_sign p) (fraction_order B (num 17*r) one P (le_refl _) hP
        (le_congr (.eqRefl _) (Common.mul_one_right _).eqSymm ration)))
  have mulpay := multiply_monotone d _ _ (fraction_sign (num 17) P hP) right
  have prod : Γ ⊢[PRAAx] multiply d (fraction T W) ≐ fraction (num 4352*V+num 17) E :=
    (fraction_mul (num 17) T P W hP hW).eqTrans
      (RationalNonnegativePowers.fraction_congr (by dsimp only [T]; ipra_ring) (by dsimp only [E,W,P]; ipra_ring))
  have saved : Γ ⊢[PRAAx] fraction one (num 64) ≐ fraction (num 1024) E :=
    (fraction_refine one (num 64) (num 1024) h64 (Common.one_le_succ (num 1023))).eqTrans
      (RationalNonnegativePowers.fraction_congr (Common.mul_one_right _) (by dsimp only [E]; ipra_ring))
  have value : Γ ⊢[PRAAx] add (fraction (num 4352*V+num 17) E) (fraction one (num 64)) ≐
      fraction (num 4352*V+num 1041) E :=
    (RationalAlgebra.add_congr (.eqRefl _) saved).eqTrans
      ((same_fraction_add _ _ _ hE).eqTrans (RationalNonnegativePowers.fraction_congr (by ipra_ring) (.eqRefl _)))
  exact .andI V128 (rationalLE_congr (.eqRefl _) value
    (add_monotone _ _ _ _ (transitive start (rationalLE_congr (.eqRefl _) prod mulpay)) (reflexive _)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftExactLogCharge
