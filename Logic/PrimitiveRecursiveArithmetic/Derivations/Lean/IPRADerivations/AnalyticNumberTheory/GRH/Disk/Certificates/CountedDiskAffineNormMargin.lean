import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskAffineLogHarnack
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskDyadicLogMargin

/-! # Pay the affine Harnack bound at an exact dyadic norm threshold -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskAffineNormMargin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalMetric (bounded)
open GaussianRationalLowerBounds (lower norm_positive)
open GaussianPositiveRealArithmetic (sign sign_add sign_multiply)
open RationalArithmetic (add multiply negative multiply_monotone)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalAlgebra (add_congr multiply_congr multiply_commutative multiply_associative multiply_add
  multiply_negative negative_congr negative_antitone)
open GaussianRationalSyntheticBounds (add_monotone)
open CountedDiskMercatorSchedule (outsideRoots denominator)
open CountedDiskMercatorNormalization (affineProduct)
open CountedDiskPoissonKernelMean (query query_bound)
open CountedDiskMercatorHarnack (lowerValue error)
open CountedDiskAffineLogHarnack (boundaryCap logPrecision logStage twice totalError original_log_lower)
open CountedDiskDyadicLog (logTwo scaled logTwo_lower logTwo_upper logTwo_sign same_fraction_add)
open CountedDiskDyadicLogMargin (inversionError lower_norm)
open CountedDiskMercatorLogStep (normNum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def observationClock (B : PTm n) : PTm n := num 512*(succ B)
def normExponent (B : PTm n) : PTm n := num 12*B+one
def circularCap (p B : PTm n) : PTm n := add (scaled B (logTwo p)) (fraction one (num 64))

ipra_subst observationClock
ipra_subst circularCap [CountedDiskDyadicLog.subst_logTwo, CountedDiskDyadicLog.subst_scaled]

theorem fraction_sign (a D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] sign (fraction a D) :=
  GaussianRationalL1.nonnegative_of_representation _ _ _ hD (fraction_represents a D hD)

theorem fraction_order (a b D E : PTm n) (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E)
    (h : Γ ⊢[PRAAx] le (a*E) (b*D)) :
    Γ ⊢[PRAAx] rationalLE (fraction a D) (fraction b E) :=
  GaussianRationalMetric.comparison_of_cleared _ _ _ _ _ _ hD hE
    (fraction_represents a D hD) (fraction_represents b E hE) (le_congr (mul_comm _ _) (.eqRefl _) h)

theorem fraction_mul (a b D E : PTm n) (hD : Γ ⊢[PRAAx] le one D) (hE : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] multiply (fraction a D) (fraction b E) ≐ fraction (a*b) (D*E) := by
  have h := GaussianRationalHorner.positive_product D E hD hE
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _ (RationalArithmetic.multiply_guard _ _)
    (RationalNormalForm.normalize_well_formed _ _ h)
    (RationalRepresentations.represents_multiply _ _ _ _ _ _ (fraction_represents a D hD) (fraction_represents b E hE))
    (fraction_represents _ _ h) h h
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat]
  ipra_simps

theorem scale_fraction (m a D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] scaled m (fraction a D) ≐ fraction (m*a) D :=
  (fraction_mul m a one D (le_refl _) hD).eqTrans
    (RationalNonnegativePowers.fraction_congr (.eqRefl _) (one_mul _))

theorem scale_add (m a b : PTm n) : Γ ⊢[PRAAx] scaled (a+b) m ≐ add (scaled a m) (scaled b m) :=
  (multiply_commutative (fraction (a+b) one) m).eqTrans
    ((multiply_congr (.eqRefl _) (RationalSumConstants.count_add a b).eqSymm).eqTrans
      ((multiply_add m _ _).eqTrans
        (add_congr (multiply_commutative _ _) (multiply_commutative _ _))))

theorem scale_mul (a b x : PTm n) : Γ ⊢[PRAAx] scaled a (scaled b x) ≐ scaled (a*b) x :=
  (multiply_associative (fraction a one) (fraction b one) x).eqSymm.eqTrans
    (multiply_congr (scale_fraction a b one (le_refl _)) (.eqRefl _))

theorem log_precision_later (N k : PTm n) : Γ ⊢[PRAAx] le k (logPrecision N k) :=
  le_trans (le_add_right _ _) (le_add_right _ _)

theorem log_stage_later (N D k : PTm n) : Γ ⊢[PRAAx] le (logPrecision N k) (logStage N D k) :=
  le_trans (le_add_right _ _) (le_add_right _ _)

private theorem cap_bound (p B : PTm n) : Γ ⊢[PRAAx]
    rationalLE (circularCap p B) (fraction (succ B) one) := by
  let l := logTwo p
  let c := fraction one (num 64 : PTm n)
  have a : Γ ⊢[PRAAx] rationalLE (scaled B l) (fraction B one) :=
    rationalLE_congr (.eqRefl _)
      ((scale_fraction B one one (le_refl _)).eqTrans
        (RationalNonnegativePowers.fraction_congr (Common.mul_one_right _) (.eqRefl _)))
      (multiply_monotone (fraction B one) _ _ (fraction_sign B one (le_refl _)) (logTwo_upper p))
  have b : Γ ⊢[PRAAx] rationalLE c (fraction one one) :=
    fraction_order one one (num 64) one (Common.one_le_succ _) (le_refl _) (by ipra_le 63)
  exact rationalLE_congr (.eqRefl _)
    ((RationalSumConstants.count_add B one).eqTrans
      (RationalNonnegativePowers.fraction_congr (succ_eq_add_one B).eqSymm (.eqRefl _)))
    (add_monotone _ _ _ _ a b)

private theorem cap_step (p B : PTm n) :
    Γ ⊢[PRAAx] rationalLE (negative (scaled (pred (normExponent B+normExponent B)) (logTwo p)))
      (twice (lowerValue (circularCap p B))) := by
  let l := logTwo p
  let C := circularCap p B
  let t := normExponent B
  let m := pred (t+t)
  let M := num 24*B
  let c := fraction one (num 64 : PTm n)
  have hc := Common.one_le_succ (Γ := Γ) (num 63 : PTm n)
  have clock : Γ ⊢[PRAAx] t+t ≐ succ (M+one) := by
    unfold t normExponent M
    ipra_ring
  have m_read : Γ ⊢[PRAAx] m ≐ M+one :=
    (congrAp1 LeanProofs.IPRA.Sym.pred clock).eqTrans (pred_succ _)
  have small : Γ ⊢[PRAAx] rationalLE (scaled (num 24) c) l :=
    transitive (rationalLE_congr ((scale_fraction (num 24) one (num 64) hc).eqTrans
      (RationalNonnegativePowers.fraction_congr (Common.mul_one_right _) (.eqRefl _))).eqSymm (.eqRefl _)
      (fraction_order (num 24) one (num 64) two hc (Common.one_le_succ _) (by ipra_le 16)))
      (logTwo_lower p)
  have value : Γ ⊢[PRAAx] scaled (num 24) C ≐ add (scaled M l) (scaled (num 24) c) :=
    (multiply_add _ _ _).eqTrans (add_congr (scale_mul _ _ _) (.eqRefl _))
  have target : Γ ⊢[PRAAx] add (scaled M l) l ≐ scaled m l := by
    have one_part : Γ ⊢[PRAAx] scaled one l ≐ l :=
      (multiply_commutative _ _).eqTrans
        (RationalSumConstants.multiply_one_right l (RationalHarmonicInterval.common_canonical _ _ _ _))
    exact (add_congr (.eqRefl _) one_part.eqSymm).eqTrans ((scale_add l M one).eqSymm.eqTrans
      (multiply_congr (RationalNonnegativePowers.fraction_congr m_read.eqSymm (.eqRefl _)) (.eqRefl _)))
  have grow : Γ ⊢[PRAAx] rationalLE (scaled (num 24) C) (scaled m l) :=
    rationalLE_congr value.eqSymm target (add_monotone _ _ _ _ (reflexive _) small)
  have read : Γ ⊢[PRAAx] twice (lowerValue C) ≐ negative (scaled (num 24) C) :=
    (multiply_negative _ _).eqTrans
      (negative_congr ((scale_mul two (num 12) C).eqTrans
        (multiply_congr (RationalNonnegativePowers.fraction_congr (by ipra_ring) (.eqRefl _)) (.eqRefl _))))
  exact rationalLE_congr (.eqRefl _) read.eqSymm (negative_antitone _ _ grow)

private theorem error_cap (C B V : PTm n) (hV : Γ ⊢[PRAAx] le one V)
    (hC : Γ ⊢[PRAAx] rationalLE C (fraction (succ B) one)) :
    Γ ⊢[PRAAx] rationalLE (twice (error C V)) (fraction (two*B+num 30) V) := by
  let e := fraction one V
  have a : Γ ⊢[PRAAx] rationalLE (multiply C e) (fraction (succ B) V) :=
    rationalLE_congr (multiply_commutative e C) ((multiply_commutative e (fraction (succ B) one)).eqTrans
      ((scale_fraction (succ B) one V hV).eqTrans (RationalNonnegativePowers.fraction_congr (Common.mul_one_right _) (.eqRefl _))))
      (multiply_monotone e _ _ (fraction_sign one V hV) hC)
  have b : Γ ⊢[PRAAx] multiply CountedDiskPoissonComparison.thirteen e ≐ fraction (num 13) V :=
    (scale_fraction (num 13) one V hV).eqTrans (RationalNonnegativePowers.fraction_congr (Common.mul_one_right _) (.eqRefl _))
  have total := add_monotone _ _ _ _ (add_monotone _ _ _ _ a
    (rationalLE_congr b.eqSymm (.eqRefl _) (reflexive (fraction (num 13) V)))) (reflexive e)
  have read : Γ ⊢[PRAAx] add (add (fraction (succ B) V) (fraction (num 13) V)) e ≐ fraction (B+num 15) V :=
    (add_congr (same_fraction_add _ _ _ hV) (.eqRefl _)).eqTrans
      ((same_fraction_add _ _ _ hV).eqTrans (RationalNonnegativePowers.fraction_congr (by ipra_ring) (.eqRefl _)))
  have scaled_total := multiply_monotone (fraction two one) _ _ (fraction_sign two one (le_refl _))
    (rationalLE_congr (.eqRefl _) read total)
  exact rationalLE_congr (.eqRefl _) ((scale_fraction two (B+num 15) V hV).eqTrans
    (RationalNonnegativePowers.fraction_congr (by ipra_ring) (.eqRefl _))) scaled_total

theorem paid_error (N D B : PTm n) :
    let k := observationClock B
    let p := logStage N D k
    let C := circularCap p B
    let t := normExponent B
    Γ ⊢[PRAAx] rationalLE (add (totalError C N k) (inversionError p t)) (fraction one (num 4)) := by
  let k := observationClock B
  let p := logStage N D k
  let C := circularCap p B
  let t := normExponent B
  let V := unit k
  let J := logPrecision N k
  let W := num 4+two*(t+t)
  have hV := unit_positive (Γ := Γ) k
  have hJ := unit_positive (Γ := Γ) J
  have hp := unit_positive (Γ := Γ) p
  have hVJ : Γ ⊢[PRAAx] le V (unit J) :=
    pw_le_pw_exp (Common.one_le_succ one) (log_precision_later N k)
  have hVp : Γ ⊢[PRAAx] le V (unit p) :=
    pw_le_pw_exp (Common.one_le_succ one) (le_trans (log_precision_later N k) (log_stage_later N D k))
  have first : Γ ⊢[PRAAx] rationalLE (fraction one (unit J)) (fraction one V) :=
    fraction_order _ _ _ _ hJ hV (le_congr (one_mul _).eqSymm (one_mul _).eqSymm hVJ)
  have last : Γ ⊢[PRAAx] rationalLE (inversionError p t) (fraction W V) :=
    fraction_order _ _ _ _ hp hV (mul_le_mul_left W hVp)
  have sum := add_monotone _ _ _ _
    (add_monotone _ _ _ _ first (error_cap C B V hV (cap_bound p B))) last
  have eq : Γ ⊢[PRAAx] add (add (fraction one V) (fraction (two*B+num 30) V)) (fraction W V) ≐
      fraction (num 50*B+num 39) V :=
    (add_congr (same_fraction_add _ _ _ hV) (.eqRefl _)).eqTrans
      ((same_fraction_add _ _ _ hV).eqTrans
        (RationalNonnegativePowers.fraction_congr (by dsimp only [W,t,normExponent]; ipra_ring) (.eqRefl _)))
  have small : Γ ⊢[PRAAx] le (num 4*(num 50*B+num 39)) k :=
    le_of_eq_add (d := num 312*B+num 356) (by dsimp only [k,observationClock]; ipra_ring)
  have enough := le_trans small (le_trans (le_succ_self k) (RationalClosure.succ_le_two_pow k))
  exact transitive (rationalLE_congr (.eqRefl _) eq sum)
    (fraction_order _ _ _ _ hV (Common.one_le_succ _) (le_congr (mul_comm _ _) (one_mul _).eqSymm enough))

/-- The original counted affine product satisfies an exact dyadic norm
lower bound from the finite circular cap at the computed stage. -/
theorem finite_norm_margin (R U B v : PTm n)
    (hR : Γ ⊢[PRAAx] CountedDiskBlaschkeCount.rootRadii R (length R))
    (hU : Γ ⊢[PRAAx] outsideRoots U) (hv : Γ ⊢[PRAAx] bounded v (num 12) one)
    (hcircle :
      let N := length R+length U
      let k := observationClock B
      let p := logStage N (denominator U) k
      Γ ⊢[PRAAx] boundaryCap R U k (circularCap p B)) :
    Γ ⊢[PRAAx] lower (affineProduct R U (query v)) one (pw two (normExponent B)) := by
  let N := length R+length U
  let D := denominator U
  let k := observationClock B
  let p := logStage N D k
  let C := circularCap p B
  let t := normExponent B
  let q := affineProduct R U (query v)
  have hc : Γ ⊢[PRAAx] RationalNormalForm.wellFormed C := RationalArithmetic.add_guard _ _
  have hC : Γ ⊢[PRAAx] sign C := sign_add _ _
    (sign_multiply _ _ (fraction_sign B one (le_refl one)) (logTwo_sign p))
    (fraction_sign one (num 64) (Common.one_le_succ _))
  have h := original_log_lower R U k v C hR hU hv hc hC hcircle
  have pos := (CountedDiskAffineLogFold.original_affine_product R U p (query v) hR hU (query_bound v hv)).andE₁
  have hD : Γ ⊢[PRAAx] le one D :=
    le_trans (Common.one_le_succ (num 224)) (le_add_right _ _)
  have hq : Γ ⊢[PRAAx] le one (normNum q) :=
    norm_positive q one (pw D N) (le_refl _) (pw_one_le hD N) pos
  exact lower_norm q p t (totalError C N k) (le_add_left one _) hq (transitive (cap_step p B) h) (paid_error N D B)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskAffineNormMargin
