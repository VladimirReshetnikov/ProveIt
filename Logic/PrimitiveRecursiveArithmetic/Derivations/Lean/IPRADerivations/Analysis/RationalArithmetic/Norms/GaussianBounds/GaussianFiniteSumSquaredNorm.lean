import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianBudgets.GaussianRationalRelativeTwoTerm
import IPRADerivations.Analysis.Optimization.Convexity.Secants.RationalConvexSecants
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants
import IPRADerivations.Analysis.Polynomials.RootFinding.Deflation.GaussianRationalDeflationError
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSum

/-!
# Squared norm of an actual finite Gaussian rational sum

The numerical sum length is internal to iPRA. The induction uses the
square of the difference between the current sum and a multiple of
the next term, after clearing the positive Gaussian denominators.
-/

namespace LeanProofs.IPRA.Analysis.GaussianFiniteSumSquaredNorm

open_ipra
open GaussianRationalHorner (qzero qadd qadd_represents positive_product scalar_congr scalar_rescale)
open GaussianRationalMetric (qnormSq subst_qnormSq qnormSq_represents qnormSq_canonical comparison_to_cleared comparison_of_cleared)
open ComplexLogarithmRemainder (normSq normSq_eval)
open GaussianRootAlgebra (re_add im_add re_sub im_sub re_scale im_scale)
open RationalArgmin (rationalLE subst_rationalLE rationalLE_congr reflexive denominator_positive)
open RationalSupMetric (denominatorOf)
open RationalConvexSecants (scale nonnegative naturalNumerator nonnegative_representation
  multiply_natural_representation add_natural_representation)
open RationalArithmetic (add)
open GaussianRationalSyntheticBounds (natCode subst_natCode natCode_represents natCode_multiply)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalDeflationError (zeroBody zero_sum zero_term)
open GaussianRationalLinearProduct (scalar_zero_add scalar_zero_code)
open RationalAlgebra (multiply_commutative multiply_congr add_congr)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem native_step (k a b : PTm n) :
    Γ ⊢[PRAAx] le (k*normSq (ComplexLogarithmRemainder.add a b))
      (succ k*(normSq a+k*normSq b)) := by
  refine le_of_eq_add (d := normSq (GaussianRootAlgebra.sub a (ComplexLogarithmRemainder.scale k b))) ?_
  apply deriveNat
  ipra_simps
  simp only [normSq_eval, re_add, im_add, re_sub, im_sub, re_scale, im_scale]
  ring

private theorem rescale_natural (x a D t : PTm n) (h : Γ ⊢[PRAAx] RationalArithmetic.represents x (ZT.ofNat a) D) :
    Γ ⊢[PRAAx] RationalArithmetic.represents x (ZT.ofNat (a*t)) (D*t) := by
  refine scalar_congr (.eqRefl _) ?_ (.eqRefl _) (scalar_rescale x (ZT.ofNat a) D t h)
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]

/-- Add one term to a prefix of positive length. -/
theorem squared_norm_step (k u v S : PTm n) (hk : Γ ⊢[PRAAx] le one k) (hS : Γ ⊢[PRAAx] nonnegative S)
    (ih : Γ ⊢[PRAAx] rationalLE (qnormSq u) (scale k S)) :
    Γ ⊢[PRAAx] rationalLE (qnormSq (qadd u v)) (scale (succ k) (add S (qnormSq v))) := by
  let E := GaussianRationalThreeTermBudget.denominator u v qzero qzero
  let a := GaussianRationalThreeTermBudget.numerator0 u v qzero qzero
  let b := GaussianRationalThreeTermBudget.numerator1 u v qzero qzero
  let Q := E*E
  let D := denominatorOf S
  let s := naturalNumerator S
  have hE : Γ ⊢[PRAAx] le one E := GaussianRationalThreeTermBudget.denominator_positive u v qzero qzero
  have hQ : Γ ⊢[PRAAx] le one Q := positive_product E E hE hE
  have hD : Γ ⊢[PRAAx] le one D := denominator_positive S
  have ha : Γ ⊢[PRAAx] GaussianRationalHorner.represents u a E :=
    GaussianRationalThreeTermBudget.first_represents u v qzero qzero
  have hb : Γ ⊢[PRAAx] GaussianRationalHorner.represents v b E :=
    GaussianRationalThreeTermBudget.second_represents u v qzero qzero
  have normA := qnormSq_represents u a E hE ha
  have normB := qnormSq_represents v b E hE hb
  have normSum := qnormSq_represents (qadd u v) (ComplexLogarithmRemainder.add a b) E hE
    (qadd_represents u v a b E hE ha hb)
  have valueS : Γ ⊢[PRAAx] RationalArithmetic.represents S (ZT.ofNat s) D := nonnegative_representation S hS
  have first : Γ ⊢[PRAAx] le (D*normSq a) ((k*s)*Q) :=
    comparison_to_cleared _ _ _ _ _ _ normA (multiply_natural_representation k S s D valueS) ih
  have cross := mul_le_mul_right D (native_step (Γ := Γ) k a b)
  have mid : Γ ⊢[PRAAx] le (k*(D*normSq (ComplexLogarithmRemainder.add a b)))
      (succ k*(D*normSq a+k*(D*normSq b))) := le_congr (by ipra_ring) (by ipra_ring) cross
  have last := mul_le_mul_left (succ k) (add_le_add_right (k*(D*normSq b)) first)
  have mean : Γ ⊢[PRAAx] le (D*normSq (ComplexLogarithmRemainder.add a b)) (succ k*(s*Q+normSq b*D)) :=
    RationalValueBounds.positive_cancel hk
      (le_trans mid (le_congr (.eqRefl _) (by ipra_ring) last))
  have sqB : Γ ⊢[PRAAx] RationalArithmetic.represents (qnormSq v) (ZT.ofNat (normSq b*D)) (D*Q) :=
    scalar_congr (.eqRefl _) (ZT.derive rfl) (mul_comm Q D) (rescale_natural _ _ Q D normB)
  have terms := add_natural_representation S (qnormSq v) (s*Q) (normSq b*D) (D*Q)
    (positive_product D Q hD hQ) (rescale_natural _ _ D Q valueS) sqB
  exact comparison_of_cleared _ _ _ _ _ _ hQ (positive_product D Q hD hQ) normSum
    (multiply_natural_representation _ _ _ _ terms)
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right Q mean))

private theorem norm_congr {u v : PTm n} (h : Γ ⊢[PRAAx] u ≐ v) :
    Γ ⊢[PRAAx] qnormSq u ≐ qnormSq v := by
  ipra_congr (qnormSq (var 0) : PTm 1) with [h] using [subst_qnormSq]

theorem squared_norm_nonnegative (u : PTm n) : Γ ⊢[PRAAx] nonnegative (qnormSq u) :=
  comparison_of_cleared _ _ _ _ _ _ (le_refl one)
    (positive_product _ _ (raw_den_positive u) (raw_den_positive u)) (natCode_represents zero)
    (qnormSq_represents u (rawGaussian u) (rawDen u) (raw_den_positive u) (raw_represents u))
    (le_congr (mul_zero _).eqSymm (.eqRefl _) (zero_le _))

private theorem squared_norm_zero : Γ ⊢[PRAAx] qnormSq (qzero : PTm n) ≐ natCode zero := by
  have raw := qnormSq_represents (Γ := Γ) qzero ComplexLogarithmRemainder.zeroCode one (le_refl one)
    (GaussianRationalHorner.zero_represents one)
  have value : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (normSq ComplexLogarithmRemainder.zeroCode)) (ZT.ofNat zero) := by
    apply ZT.derive
    simpa only [ZT.toZ_ofNat] using natEq (ComplexLogarithmRemainder.normSq_zero (Γ := Γ))
  have rep := scalar_congr (.eqRefl _) value (one_mul one) raw
  exact RationalFiniteSum.canonical_equal _ _ _ _ _ _ (qnormSq_canonical _)
    (RationalNormalForm.normalize_well_formed _ _ (le_refl one)) rep (natCode_represents zero)
    (le_refl one) (le_refl one) (ZT.derive rfl)

def normBody (t : PTm 2) : PTm 2 := qnormSq t

theorem norm_term (t : PTm 2) (i x : PTm n) :
    RationalFiniteSum.term (normBody t) i x = qnormSq (inst2 t i x) := by
  simp only [normBody, RationalFiniteSum.term, inst2, subst_qnormSq]

theorem sum_norms_nonnegative (t : PTm 2) (k x : PTm n) :
    Γ ⊢[PRAAx] nonnegative (RationalFiniteSum.sum (normBody t) k x) := by
  refine rationalLE_congr (zero_sum k zero) (.eqRefl _) ?_
  refine RationalFiniteSum.sum_monotone zeroBody (normBody t) k zero x (.allI (.impI ?_))
  simpa only [Syn.shift, PTm.subst_zero, norm_term, zero_term, nonnegative] using
    (squared_norm_nonnegative (Γ := _ :: Γ.map Fm.shift) (inst2 t (var 0) (Syn.shift x)))

private def sumLaw (t : PTm 2) (k x : PTm n) : Fm PTm n :=
  rationalLE (qnormSq (GaussianRationalFiniteSum.sum t k x))
    (scale k (RationalFiniteSum.sum (normBody t) k x))

ipra_subst sumLaw [subst_rationalLE, subst_qnormSq, GaussianRationalFiniteSum.subst_sum,
  scale, RationalArithmetic.subst_multiply, subst_natCode, RationalFiniteSum.subst_sum]

private theorem sum_law_zero (t : PTm 2) (x : PTm n) : Γ ⊢[PRAAx] sumLaw t zero x := by
  have left := (norm_congr (GaussianRationalFiniteSum.sum_zero (Γ := Γ) t x)).eqTrans squared_norm_zero
  have row := (RationalFiniteSum.sum_zero (Γ := Γ) (normBody t) x).eqTrans scalar_zero_code.eqSymm
  have right := (multiply_congr (.eqRefl (natCode zero)) row).eqTrans
    ((natCode_multiply zero zero).eqTrans (GaussianRationalSyntheticBounds.natCode_congr (zero_mul zero)))
  exact rationalLE_congr left.eqSymm right.eqSymm (reflexive _)

private theorem sum_law_one (t : PTm 2) (x : PTm n) : Γ ⊢[PRAAx] sumLaw t one x := by
  let u := inst2 t zero x
  let a := qnormSq u
  have left := (norm_congr (GaussianRationalFiniteSum.sum_succ (Γ := Γ) t zero x)).eqTrans
    ((norm_congr (qadd_congr (GaussianRationalFiniteSum.sum_zero t x) (.eqRefl u))).eqTrans
      (GaussianRationalRelativeTwoTerm.norm_recode u))
  have row := (RationalFiniteSum.sum_zero (Γ := Γ) (normBody t) x).eqTrans scalar_zero_code.eqSymm
  have read := RationalFiniteSum.sum_succ (Γ := Γ) (normBody t) zero x
  rw [norm_term] at read
  have small := read.eqTrans
    ((add_congr row (.eqRefl a)).eqTrans (scalar_zero_add a (qnormSq_canonical u)))
  have right := (multiply_congr (.eqRefl (natCode one)) small).eqTrans
    ((multiply_commutative (natCode one) a).eqTrans (RationalSumConstants.multiply_one_right a (qnormSq_canonical u)))
  exact rationalLE_congr left.eqSymm right.eqSymm (reflexive _)

private theorem sum_law_step (t : PTm 2) (k x : PTm n) (ih : Γ ⊢[PRAAx] sumLaw t k x) :
    Γ ⊢[PRAAx] sumLaw t (succ k) x := by
  refine .orE (zero_or_succ k) ?_ ?_
  · let φ := sumLaw t (succ (var 0)) (Syn.shift x)
    have e : (k ≐ zero) :: Γ ⊢[PRAAx] zero ≐ k := Prf.hyp0.eqSymm
    simpa only [φ, subst_sumLaw, PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
      Syn.subst_inst_shift] using Prf.eqSubst1 φ e (by
        simpa only [φ, subst_sumLaw, PTm.subst_succ, PTm.subst_zero, Syn.subst_var, Syn.inst_zero,
          Syn.subst_inst_shift] using (sum_law_one (Γ := (k ≐ zero) :: Γ) t x))
  · let Δ := (k ≐ succ (pred k)) :: Γ
    have hk : Δ ⊢[PRAAx] le one k := Common.one_le_of_pos Prf.hyp0
    have step := squared_norm_step k (GaussianRationalFiniteSum.sum t k x) (inst2 t k x)
      (RationalFiniteSum.sum (normBody t) k x) hk (sum_norms_nonnegative t k x) ih.wk
    have read := RationalFiniteSum.sum_succ (Γ := Δ) (normBody t) k x
    rw [norm_term] at read
    exact rationalLE_congr (norm_congr (GaussianRationalFiniteSum.sum_succ t k x)).eqSymm
      (multiply_congr (.eqRefl (natCode (succ k))) read.eqSymm) step

/-- Runtime finite Cauchy–Schwarz with the exact number of original summands. -/
theorem finite_sum_squared_norm (t : PTm 2) (k x : PTm n) :
    Γ ⊢[PRAAx] rationalLE (qnormSq (GaussianRationalFiniteSum.sum t k x))
      (scale k (RationalFiniteSum.sum (normBody t) k x)) := by
  have all : Γ ⊢[PRAAx] .all (sumLaw t (var 0) (Syn.shift x)) := by
    ipra_qfind (le_QF _ _) [subst_sumLaw]
    · exact sum_law_zero t x
    · exact sum_law_step t (var 0) (Syn.shift x) Prf.hyp0
  have h : Γ ⊢[PRAAx] sumLaw t k x := by
    simpa only [subst_sumLaw, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE k
  exact h

end LeanProofs.IPRA.Analysis.GaussianFiniteSumSquaredNorm
