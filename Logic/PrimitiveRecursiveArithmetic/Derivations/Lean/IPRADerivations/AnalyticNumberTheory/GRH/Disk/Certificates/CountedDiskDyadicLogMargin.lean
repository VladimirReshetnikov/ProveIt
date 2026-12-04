import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Certificates.CountedDiskDyadicLog
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorLogStep
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalHalfNinthProductLower

/-! # Invert a finite lower estimate for the original norm logarithm -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskDyadicLogMargin

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianCoefficientNameBounds (unit)
open GaussianPositiveRationalLogarithm (sample source)
open GaussianRationalMetric (bounded)
open GaussianRationalLowerBounds (lower lower_from_representation)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open CountedDiskMercatorLogStep (normNum normDen norm_den_positive)
open CountedDiskDyadicLog (logTwo scaled logTwo_lower dyadic_upper inverse_dyadic_upper)
open RationalArithmetic (add multiply negative)
open RationalArgmin (rationalLE rationalLE_congr transitive reflexive)
open RationalAlgebra (add_congr add_commutative add_associative swap_tail multiply_add multiply_commutative)
open GaussianRationalSyntheticBounds (add_monotone)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem scaled_succ (m x : PTm n) (hx : Γ ⊢[PRAAx] RationalNormalForm.wellFormed x) :
    Γ ⊢[PRAAx] scaled (succ m) x ≐ add (scaled m x) x := by
  have b : Γ ⊢[PRAAx] add (fraction m one) (fraction one one) ≐ fraction (succ m) one :=
    (RationalSumConstants.count_add m one).eqTrans
      (RationalNonnegativePowers.fraction_congr (succ_eq_add_one m).eqSymm (.eqRefl _))
  have start := (multiply_commutative (fraction (succ m) one) x).eqTrans
    (RationalAlgebra.multiply_congr (.eqRefl x) b.eqSymm)
  exact start.eqTrans ((multiply_add x _ _).eqTrans
    (add_congr (multiply_commutative x (fraction m one)) (RationalSumConstants.multiply_one_right x hx)))

private theorem logTwo_canonical (p : PTm n) :
    Γ ⊢[PRAAx] RationalNormalForm.wellFormed (logTwo p) :=
  RationalHarmonicInterval.common_canonical _ _ _ _

private theorem quarter_canonical :
    Γ ⊢[PRAAx] RationalNormalForm.wellFormed (fraction one (num 4) : PTm n) :=
  RationalNormalForm.normalize_well_formed _ _ (Common.one_le_succ _)

/-- The negative logarithmic estimates for consecutive dyadic scales are
incompatible with a total finite error at most one quarter. -/
theorem separate_scales (p m : PTm n) (P : Fm PTm n)
    (h : Γ ⊢[PRAAx] rationalLE (negative (scaled m (logTwo p)))
        (add (negative (scaled (succ m) (logTwo p))) (fraction one (num 4)))) : Γ ⊢[PRAAx] P := by
  let l := logTwo p
  let s := scaled m l
  let t := scaled (succ m) l
  let c := fraction one (num 4 : PTm n)
  have left : Γ ⊢[PRAAx] add (negative s) t ≐ l :=
    (add_congr (.eqRefl _) (scaled_succ m l (logTwo_canonical p))).eqTrans
      ((add_commutative _ _).eqTrans ((add_congr (add_commutative s l) (.eqRefl _)).eqTrans
        (RationalHalfNinthProductLower.add_negative_cancel l s (logTwo_canonical p))))
  have right : Γ ⊢[PRAAx] add (add (negative t) c) t ≐ c :=
    (add_congr (add_commutative _ _) (.eqRefl _)).eqTrans
      ((swap_tail c (negative t) t).eqTrans (RationalHalfNinthProductLower.add_negative_cancel c t quarter_canonical))
  have impossible := transitive (logTwo_lower p)
    (rationalLE_congr left right (add_monotone _ _ _ _ h (reflexive t)))
  have clear := GaussianRationalMetric.comparison_to_cleared _ _ one one two (num 4)
    (fraction_represents _ _ (Common.one_le_succ _)) (fraction_represents _ _ (Common.one_le_succ _)) impossible
  have tooBig : Γ ⊢[PRAAx] le (num 4 : PTm n) two := le_congr (Common.mul_one_right _) (one_mul _) clear
  exact lt_irrefl two P (lt_of_lt_of_le (by ipra_le 1) tooBig)

def inversionError (p t : PTm n) : PTm n := fraction (num 4+two*(t+t)) (unit p)

/-- A finite lower observation with one dyadic step of reserve gives an
exact coded lower norm for the original Gaussian point. -/
theorem lower_norm (q p t E : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (hn : Γ ⊢[PRAAx] le one (normNum q))
    (hlog : Γ ⊢[PRAAx] rationalLE (negative (scaled (pred (t+t)) (logTwo p)))
      (add (fstT (sample p (normNum q) (normDen q))) E))
    (herror : Γ ⊢[PRAAx] rationalLE (add E (inversionError p t)) (fraction one (num 4))) :
    Γ ⊢[PRAAx] lower q one (pw two t) := by
  let a := normNum q
  let b := normDen q
  let m := pred (t+t)
  let D := pw two (t+t)
  let L := negative (scaled m (logTwo p))
  let s := fstT (sample p a b)
  have hstep : Γ ⊢[PRAAx] t+t ≐ succ m := Common.pos_of_one_le (le_trans ht (le_add_right _ _))
  have src : Γ ⊢[PRAAx] source a b := .andI hn (norm_den_positive q)
  refine .orE (lt_or_le (a*D) b) ?_ ?_
  · let Δ := lt (a*D) b :: Γ
    have show_small : Δ ⊢[PRAAx] le (a*D) b := le_of_lt Prf.hyp0
    have bound : Δ ⊢[PRAAx] rationalLE s (add (negative (scaled (t+t) (logTwo p))) (inversionError p t)) :=
      inverse_dyadic_upper p a b (t+t) src.wk show_small
    have target : Δ ⊢[PRAAx] negative (scaled (t+t) (logTwo p)) ≐ negative (scaled (succ m) (logTwo p)) :=
      RationalAlgebra.negative_congr (RationalAlgebra.multiply_congr
        (RationalNonnegativePowers.fraction_congr hstep.wk (.eqRefl _)) (.eqRefl _))
    let T := negative (scaled (succ m) (logTwo p))
    let W := inversionError p t
    have bounded : Δ ⊢[PRAAx] rationalLE s (add T W) :=
      rationalLE_congr (.eqRefl _) (add_congr target (.eqRefl _)) bound
    have align : Δ ⊢[PRAAx] add (add T W) E ≐ add T (add E W) :=
      (add_associative T W E).eqTrans (add_congr (.eqRefl _) (add_commutative W E))
    have first : Δ ⊢[PRAAx] rationalLE L (add T (add E W)) :=
      transitive hlog.wk (rationalLE_congr (.eqRefl _) align
        (add_monotone _ _ _ _ bounded (reflexive E)))
    exact separate_scales p m _ (transitive first (add_monotone _ _ _ _ (reflexive T) herror.wk))
  · let Δ := le b (a*D) :: Γ
    have e : Δ ⊢[PRAAx] a*D ≐ pw two t*pw two t*normNum q :=
      (congrMul (.eqRefl _) (pw_add two t t)).eqTrans (by dsimp only [a]; ipra_ring)
    apply lower_from_representation q (rawGaussian q) (rawDen q) one (pw two t)
      (raw_den_positive q) (pw_one_le (Common.one_le_succ one) t) (raw_represents q)
    exact le_congr (show Δ ⊢[PRAAx] b ≐ one*one*(rawDen q*rawDen q) by unfold b normDen; ipra_ring)
      e Prf.hyp0

/-- An actual dyadic norm cap gives the upper scalar logarithm bound for its
literal squared-norm codes, with the same original finite error. -/
theorem upper_log (q p m : PTm n) (hn : Γ ⊢[PRAAx] le one (normNum q))
    (h : Γ ⊢[PRAAx] bounded q (pw two m) one) : Γ ⊢[PRAAx]
    rationalLE (fstT (sample p (normNum q) (normDen q)))
      (add (scaled (m+m) (logTwo p)) (fraction (num 4+two*(m+m)) (unit p))) := by
  have raw := GaussianRationalMetric.bounded_to_cleared q (rawGaussian q) (rawDen q) (pw two m) one
    (raw_den_positive q) (le_refl one) (raw_represents q) h
  have order : Γ ⊢[PRAAx] le (normNum q) (normDen q*pw two (m+m)) :=
    le_congr (by unfold normNum; ipra_ring)
      ((mul_comm _ _).eqTrans (congrMul (.eqRefl _) (pw_add two m m).eqSymm)) raw
  exact dyadic_upper p _ _ _ (.andI hn (norm_den_positive q)) order

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskDyadicLogMargin
