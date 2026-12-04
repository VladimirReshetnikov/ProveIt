import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Outer.NonprincipalOuterGainBlocks
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Outer.NonprincipalOuterMeshExponential

import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveAxisBound
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianBudgets.GaussianRationalSyntheticBounds

/-!
# The residual-product drop across a literal harmonic interval

At successive positive integer arguments, the fractional product drops
by at least its current value divided by 257 times the argument.
The comparison uses the same dense mesh and its original product codes.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterGainDrop

open_ipra
open LeanProofs.IPRA.Analysis
open NonprincipalOuterExponentialTelescope
  (strideProduct strideProductAt stride_zero_at stride_positive_at gainNumerator gainDenominator gainNumeratorAt gainDenominatorAt)
open NonprincipalOuterMeshExponential (meshLength)
open NonprincipalOuterGainBlocks (stride_split_at block_gain_bound_at)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents)
open GaussianRationalHorner (qadd positive_product qadd_represents canonical_unique qadd_canonical
  ofGaussian_canonical represents_congr)
open GaussianRationalSyntheticDivision (rescale_to qadd_congr)
open ComplexLogarithmRemainder (add scale eval_re_code eval_im_code)
open GaussianRootAlgebra (equal equal_of_values re_add im_add re_scale im_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" x:max => Groth.ι (IPRA.Q.mk Γ x)

def numeratorAt (f : ℕ) (Q N : PTm n) : PTm n := gainNumeratorAt f Q (meshLength N Q)
def denominatorAt (f : ℕ) (Q N : PTm n) : PTm n := gainDenominatorAt f Q (meshLength N Q)

def dropNumeratorAt (f : ℕ) (Q N : PTm n) : PTm n :=
  monus (numeratorAt f Q N*denominatorAt f Q (succ N)) (numeratorAt f Q (succ N)*denominatorAt f Q N)

def dropDenominatorAt (f : ℕ) (Q N : PTm n) : PTm n := denominatorAt f Q N*denominatorAt f Q (succ N)

ipra_subst numeratorAt [NonprincipalOuterExponentialTelescope.subst_gainNumeratorAt,meshLength]
ipra_subst denominatorAt [NonprincipalOuterExponentialTelescope.subst_gainDenominatorAt,meshLength]
ipra_subst dropNumeratorAt
ipra_subst dropDenominatorAt

theorem denominator_positive_at (f : ℕ) (Q N : PTm n) : Γ ⊢[PRAAx] le one (denominatorAt f Q N) :=
  stride_positive_at f (succ (num f)*Q+one) (meshLength N Q) (le_add_left one _)

private theorem mesh_index (Q N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] Q+meshLength N Q ≐ Q*N := by
  have h : Γ ⊢[PRAAx] le Q (Q*N) :=
    le_congr (Common.mul_one_right Q) (.eqRefl _) (mul_le_mul_left Q hN)
  exact (eq_add_of_le h).eqSymm

private theorem mesh_succ (Q N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] meshLength (succ N) Q ≐ meshLength N Q+Q := by
  unfold meshLength
  exact ((congrMonus (mul_succ Q N) (.eqRefl Q)).eqTrans (add_monus _ _)).eqTrans
    ((mesh_index Q N hN).eqSymm.eqTrans (add_comm _ _))

theorem numerator_succ_at (f : ℕ) (Q N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] numeratorAt f Q (succ N) ≐ numeratorAt f Q N*gainNumeratorAt f (Q*N) Q := by
  let k := meshLength N Q
  let A := succ (num f)*Q
  have shift : Γ ⊢[PRAAx] A+succ (num f)*k ≐ succ (num f)*(Q*N) :=
    (by dsimp only [A]; ipra_ring : Γ ⊢[PRAAx] A+succ (num f)*k ≐ succ (num f)*(Q+k)).eqTrans
      (congrMul (.eqRefl _) (mesh_index Q N hN))
  have first : Γ ⊢[PRAAx] strideProductAt f A (meshLength (succ N) Q) ≐ strideProductAt f A (k+Q) := by
    ipra_congr (strideProductAt f (var 0) (var 1) : PTm 2) with [.eqRefl A,mesh_succ Q N hN]
  have last : Γ ⊢[PRAAx] strideProductAt f (A+succ (num f)*k) Q ≐ strideProductAt f (succ (num f)*(Q*N)) Q := by
    ipra_congr (strideProductAt f (var 0) (var 1) : PTm 2) with [shift,.eqRefl Q]
  exact first.eqTrans ((stride_split_at f A k Q).eqTrans (congrMul (.eqRefl _) last))

theorem denominator_succ_at (f : ℕ) (Q N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] denominatorAt f Q (succ N) ≐ denominatorAt f Q N*gainDenominatorAt f (Q*N) Q := by
  let k := meshLength N Q
  let A := succ (num f)*Q+one
  have shift : Γ ⊢[PRAAx] A+succ (num f)*k ≐ succ (num f)*(Q*N)+one :=
    (by dsimp only [A]; ipra_ring : Γ ⊢[PRAAx] A+succ (num f)*k ≐ succ (num f)*(Q+k)+one).eqTrans
      (congrAdd (congrMul (.eqRefl _) (mesh_index Q N hN)) (.eqRefl _))
  have first : Γ ⊢[PRAAx] strideProductAt f A (meshLength (succ N) Q) ≐ strideProductAt f A (k+Q) := by
    ipra_congr (strideProductAt f (var 0) (var 1) : PTm 2) with [.eqRefl A,mesh_succ Q N hN]
  have last : Γ ⊢[PRAAx] strideProductAt f (A+succ (num f)*k) Q ≐ strideProductAt f (succ (num f)*(Q*N)+one) Q := by
    ipra_congr (strideProductAt f (var 0) (var 1) : PTm 2) with [shift,.eqRefl Q]
  exact first.eqTrans ((stride_split_at f A k Q).eqTrans (congrMul (.eqRefl _) last))

private theorem successive_order_at (f : ℕ) (Q N : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le ((succ (num f)*succ N+one)*(numeratorAt f Q (succ N)*denominatorAt f Q N))
      ((succ (num f)*succ N)*(numeratorAt f Q N*denominatorAt f Q (succ N))) := by
  let A := Q*N
  let C := succ (num f)*succ N
  let P := numeratorAt f Q N
  let B := denominatorAt f Q N
  let P' := gainNumeratorAt f A Q
  let B' := gainDenominatorAt f A Q
  have step : Γ ⊢[PRAAx] le (A+Q) (Q*succ N) :=
    le_congr (.eqRefl _) (mul_succ Q N).eqSymm (le_refl _)
  have segment : Γ ⊢[PRAAx] le ((C+one)*P') (C*B') :=
    Common.mul_cancel_le hQ
      (le_congr (by dsimp only [C,P']; ipra_ring) (by dsimp only [C,B']; ipra_ring)
        (block_gain_bound_at f A (Q*succ N) Q step))
  have pe := numerator_succ_at f Q N hN
  have be := denominator_succ_at f Q N hN
  exact le_congr
    ((by ipra_ring : Γ ⊢[PRAAx] P*B*((C+one)*P') ≐ (C+one)*((P*P')*B)).eqTrans
      (congrMul (.eqRefl _) (congrMul pe.eqSymm (.eqRefl _))))
    ((by ipra_ring : Γ ⊢[PRAAx] P*B*(C*B') ≐ C*(P*(B*B'))).eqTrans
      (congrMul (.eqRefl _) (congrMul (.eqRefl _) be.eqSymm)))
    (mul_le_mul_left (P*B) segment)

theorem cross_decreases_at (f : ℕ) (Q N : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le (numeratorAt f Q (succ N)*denominatorAt f Q N)
      (numeratorAt f Q N*denominatorAt f Q (succ N)) := by
  let C := succ (num f)*succ N
  let x := numeratorAt f Q (succ N)*denominatorAt f Q N
  have hC : Γ ⊢[PRAAx] le one C :=
    Common.one_le_mul _ _ (Common.one_le_succ (num f)) (Common.one_le_succ _)
  have weak : Γ ⊢[PRAAx] le (C*x) ((C+one)*x) :=
    mul_le_mul_right x (le_add_right C one)
  exact Common.mul_cancel_le hC (le_trans weak (successive_order_at f Q N hQ hN))

/-- On the common denominatorAt f of the old and new products, the decrease
pays the old product with the stride-dependent factor times the argument. -/
theorem drop_payment_at (f : ℕ) (Q N : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le (numeratorAt f Q N*denominatorAt f Q (succ N)) (succ (two*succ (num f))*N*dropNumeratorAt f Q N) := by
  let C := succ (num f)*succ N
  let x := numeratorAt f Q (succ N)*denominatorAt f Q N
  let y := numeratorAt f Q N*denominatorAt f Q (succ N)
  let g := dropNumeratorAt f Q N
  have sh : Γ ⊢[PRAAx] y ≐ x+g := eq_add_of_le (cross_decreases_at f Q N hQ hN)
  have hs : Γ ⊢[PRAAx] le ((C+one)*x) (C*y) := successive_order_at f Q N hQ hN
  have mid : Γ ⊢[PRAAx] le y ((C+one)*g) := by
    have e := natEq sh
    ipra_le sl hs using
      linear_combination -(𝔞 C+1)*e
  have fac : Γ ⊢[PRAAx] le (C+one) (succ (two*succ (num f))*N) := by
    dsimp only [C]
    ipra_le 𝔞(succ (num f)+one)*sl hN
  exact le_trans mid (mul_le_mul_right g fac)

/-- The residual product as an exact positive-axis Gaussian rational. -/
def valueAt (f : ℕ) (Q N : PTm n) : PTm n := radiusPoint (numeratorAt f Q N) (denominatorAt f Q N)

def dropValueAt (f : ℕ) (Q N : PTm n) : PTm n := radiusPoint (dropNumeratorAt f Q N) (dropDenominatorAt f Q N)

ipra_subst valueAt [GaussianDominantPairAlgebra.subst_radiusPoint]
ipra_subst dropValueAt [GaussianDominantPairAlgebra.subst_radiusPoint]

theorem drop_den_positive_at (f : ℕ) (Q N : PTm n) : Γ ⊢[PRAAx] le one (dropDenominatorAt f Q N) :=
  positive_product _ _ (denominator_positive_at f Q N) (denominator_positive_at f Q (succ N))

/-- The cleared decrease is the exact gap between the successive
positive-axis values in the original rational arithmetic. -/
theorem value_succ_add_drop_at (f : ℕ) (Q N : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] qadd (valueAt f Q (succ N)) (dropValueAt f Q N) ≐ valueAt f Q N := by
  let P := numeratorAt f Q N
  let B := denominatorAt f Q N
  let U := numeratorAt f Q (succ N)
  let C := denominatorAt f Q (succ N)
  let G := dropNumeratorAt f Q N
  let E := dropDenominatorAt f Q N
  have hB := denominator_positive_at (Γ := Γ) f Q N
  have hC := denominator_positive_at (Γ := Γ) f Q (succ N)
  have hE := drop_den_positive_at (Γ := Γ) f Q N
  have repOld := rescale_to (valueAt f Q N) (radiusNumerator P) B C E (radius_represents P B hB) (.eqRefl E)
  have repNew := rescale_to (valueAt f Q (succ N)) (radiusNumerator U) C B E (radius_represents U C hC) (mul_comm _ _)
  have rep := qadd_represents _ _ _ _ E hE repNew (radius_represents G E hE)
  have sh : Γ ⊢[PRAAx] P*C ≐ U*B+G := eq_add_of_le (cross_decreases_at f Q N hQ hN)
  have eq : Γ ⊢[PRAAx] equal (add (scale B (radiusNumerator U)) (radiusNumerator G))
      (scale C (radiusNumerator P)) := by
    apply equal_of_values
    · simp only [radiusNumerator,re_add,re_scale,eval_re_code,ZT.toZ_ofNat]
      have em := natEq sh
      ipra_simps
      linear_combination -em
    · simp only [radiusNumerator,im_add,im_scale,eval_im_code,ZT.toZ_ofNat]
      ipra_simps
      ring
  exact canonical_unique _ _ _ E (qadd_canonical _ _) (ofGaussian_canonical _ _ hB) hE
    (represents_congr (.eqRefl _) eq (.eqRefl _) rep) repOld

open GaussianRationalFiniteSum (sum sum_zero sum_succ)
open GaussianRationalReciprocal (qone)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianReciprocalHorner (qadd_commutative qadd_zero_right)
open GaussianPositiveRealArithmetic (positive positiveTerms positive_from_representation positive_sum)

theorem value_positive_at (f : ℕ) (Q N : PTm n) : Γ ⊢[PRAAx] positive (valueAt f Q N) :=
  positive_from_representation _ _ _ (ofGaussian_canonical _ _ (denominator_positive_at f Q N))
    (denominator_positive_at f Q N) (radius_represents _ _ (denominator_positive_at f Q N))

theorem drop_positive_at (f : ℕ) (Q N : PTm n) : Γ ⊢[PRAAx] positive (dropValueAt f Q N) :=
  positive_from_representation _ _ _ (ofGaussian_canonical _ _ (drop_den_positive_at f Q N))
    (drop_den_positive_at f Q N) (radius_represents _ _ (drop_den_positive_at f Q N))

theorem value_one_at (f : ℕ) (Q : PTm n) : Γ ⊢[PRAAx] valueAt f Q one ≐ qone := by
  have hz : Γ ⊢[PRAAx] meshLength one Q ≐ zero :=
    (congrMonus (Common.mul_one_right Q) (.eqRefl Q)).eqTrans (monus_self Q)
  have pz : Γ ⊢[PRAAx] numeratorAt f Q one ≐ one := by
    have e : Γ ⊢[PRAAx] strideProductAt f (succ (num f)*Q) (meshLength one Q) ≐ strideProductAt f (succ (num f)*Q) zero := by
      ipra_congr (strideProductAt f (var 0) (var 1) : PTm 2) with [.eqRefl _,hz]
    exact e.eqTrans (stride_zero_at f _)
  have dz : Γ ⊢[PRAAx] denominatorAt f Q one ≐ one := by
    have e : Γ ⊢[PRAAx] strideProductAt f (succ (num f)*Q+one) (meshLength one Q) ≐ strideProductAt f (succ (num f)*Q+one) zero := by
      ipra_congr (strideProductAt f (var 0) (var 1) : PTm 2) with [.eqRefl _,hz]
    exact e.eqTrans (stride_zero_at f _)
  exact (GaussianDominantPairAlgebra.radius_congr pz dz).eqTrans GaussianDominantPairAlgebra.radius_one

def dropBodyAt (f : ℕ) : PTm 2 := dropValueAt f (fstT (var 1)) (sndT (var 1)+var 0)

def sumDropAt (f : ℕ) (Q N L : PTm n) : PTm n := sum (dropBodyAt f) L (pairT Q N)

ipra_subst sumDropAt

theorem drop_at_at (f : ℕ) (Q N i : PTm n) :
    Γ ⊢[PRAAx] inst2 (dropBodyAt f) i (pairT Q N) ≐ dropValueAt f Q (N+i) := by
  simp only [dropBodyAt,inst2,subst_dropValueAt,subst_fstT,subst_sndT,PTm.subst_add,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (dropValueAt f (var 0) (var 1) : PTm 2) with
    [fst_pair Q N,congrAdd (snd_pair Q N) (.eqRefl i)]

private theorem sum_step_at (f : ℕ) (Q N i : PTm n) :
    Γ ⊢[PRAAx] sumDropAt f Q N (succ i) ≐ qadd (sumDropAt f Q N i) (dropValueAt f Q (N+i)) := by
  unfold sumDropAt
  exact (GaussianRationalFiniteSum.sum_succ (dropBodyAt f) i (pairT Q N)).eqTrans
    (qadd_congr (Prf.eqRefl (sum (dropBodyAt f) i (pairT Q N))) (drop_at_at f Q N i))

def sumLawAt (f : ℕ) (Q N L : PTm n) : Fm PTm n :=
  qadd (sumDropAt f Q N L) (valueAt f Q (N+L)) ≐ valueAt f Q N

ipra_subst sumLawAt

/-- Exact telescoping of the positive residual drops on any finite
window of the literal harmonic mesh. -/
theorem sum_telescope_at (f : ℕ) (Q N L : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] sumLawAt f Q N L := by
  have hn : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift N) := Order.shift_one_le hN
  have hq : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift Q) := Order.shift_one_le hQ
  have all : Γ ⊢[PRAAx] .all (sumLawAt f (Syn.shift Q) (Syn.shift N) (var 0)) := by
    ipra_qfind [subst_sumLawAt]
    · unfold sumLawAt
      have last : Γ ⊢[PRAAx] valueAt f Q (N+zero) ≐ valueAt f Q N := by
        ipra_congr (valueAt f (var 0) (var 1) : PTm 2) with [.eqRefl Q,add_zero N]
      have zeroEq : Γ ⊢[PRAAx] sumDropAt f Q N zero ≐ GaussianRationalHorner.qzero :=
        GaussianRationalFiniteSum.sum_zero (dropBodyAt f) (pairT Q N)
      have can : Γ ⊢[PRAAx] GaussianRationalHorner.canonical (valueAt f Q N) :=
        ofGaussian_canonical _ _ (denominator_positive_at f Q N)
      exact (qadd_congr zeroEq last).eqTrans (GaussianRationalSyntheticDivision.qzero_add _ can)
    · unfold sumLawAt
      let q := Syn.shift Q
      let k := Syn.shift N
      let i : PTm (n+1) := var 0
      have h : (sumLawAt f q k i :: Γ.map Fm.shift) ⊢[PRAAx] le one (k+i) :=
        le_trans hn.wk (le_add_right k i)
      let Δ := sumLawAt f q k i :: Γ.map Fm.shift
      have endpoint : Δ ⊢[PRAAx] valueAt f q (k+succ i) ≐ valueAt f q (succ (k+i)) := by
        ipra_congr (valueAt f (var 0) (var 1) : PTm 2) with [.eqRefl q,add_succ k i]
      let t := sumDropAt f q k i
      let a := dropValueAt f q (k+i)
      let b := valueAt f q (succ (k+i))
      have expand : Δ ⊢[PRAAx] qadd (sumDropAt f q k (succ i)) (valueAt f q (k+succ i)) ≐ qadd (qadd t a) b :=
        qadd_congr (sum_step_at f q k i) endpoint
      have swap : Δ ⊢[PRAAx] qadd a b ≐ qadd b a := qadd_commutative a b
      have reduce : Δ ⊢[PRAAx] qadd b a ≐ valueAt f q (k+i) := value_succ_add_drop_at f q (k+i) hq.wk h
      have ih : Δ ⊢[PRAAx] qadd t (valueAt f q (k+i)) ≐ valueAt f q k := Prf.hyp0
      exact expand.eqTrans ((qadd_associative t a b).eqTrans
        ((qadd_congr (.eqRefl t) (swap.eqTrans reduce)).eqTrans ih))
  simpa only [subst_sumLawAt,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE L

theorem sumDrop_positive_at (f : ℕ) (Q N L : PTm n) : Γ ⊢[PRAAx] positive (sumDropAt f Q N L) := by
  apply positive_sum
  refine .allI (.impI ?_)
  have e := drop_at_at f (Γ := lt (var 0) (Syn.shift L) :: Γ.map Fm.shift)
    (Syn.shift Q) (Syn.shift N) (var 0)
  simpa only [Syn.shift,subst_pairT] using
    GaussianPositiveRealArithmetic.positive_congr e.eqSymm (drop_positive_at f _ _)

open RationalCubeMidpoint (fraction fraction_represents)
open RationalArgmin (rationalLE left rationalLE_congr)
open GaussianPositiveRealArithmetic (natural_representation)
open GaussianRationalMetric (bounded comparison_of_cleared)

private theorem bounded_complement (x y : PTm n)
    (cx : Γ ⊢[PRAAx] GaussianRationalHorner.canonical x)
    (px : Γ ⊢[PRAAx] positive x) (py : Γ ⊢[PRAAx] positive y)
    (join : Γ ⊢[PRAAx] qadd x y ≐ qone) : Γ ⊢[PRAAx] bounded x one one := by
  let b := fstT y
  let B := RationalSupMetric.denominatorOf b
  let P := GaussianPositiveRealArithmetic.numerator b
  let z : PTm n := fraction zero one
  have hB := RationalArgmin.denominator_positive (Γ := Γ) b
  have zeroLe : Γ ⊢[PRAAx] rationalLE z b := comparison_of_cleared z b zero P one B (le_refl one)
    hB (fraction_represents zero one (le_refl one)) (natural_representation b py.andE₂)
    (le_congr (by ipra_ring) (.eqRefl _) (zero_le _))
  have compare := GaussianRationalSyntheticBounds.add_monotone (fstT x) (fstT x) z b
    (le_refl (left (fstT x) (fstT x))) zeroLe
  let zG : PTm n := GaussianRationalHorner.qzero
  have zReal : Γ ⊢[PRAAx] fstT zG ≐ z :=
    ((congrFst RationalGaussianEmbedding.embed_zero).eqSymm.eqTrans (fst_pair _ _)).eqTrans
      (RationalNormalForm.normalize_fixed_point _ (RationalNormalForm.normalize_well_formed _ _ (le_refl one)))
  have ez : Γ ⊢[PRAAx] RationalArithmetic.add (fstT x) z ≐ fstT x :=
    (RationalAlgebra.add_congr (.eqRefl _) zReal.eqSymm).eqTrans
      ((RationalGaussianRealPart.real_add x zG).eqSymm.eqTrans (congrFst (qadd_zero_right x cx)))
  have unitReal : Γ ⊢[PRAAx] fstT (qone : PTm n) ≐ fraction one one :=
    ((congrFst RationalGaussianEmbedding.embed_one).eqSymm.eqTrans (fst_pair _ _)).eqTrans
      (RationalNormalForm.normalize_fixed_point _ (RationalNormalForm.normalize_well_formed _ _ (le_refl one)))
  have top := ((RationalGaussianRealPart.real_add x y).eqSymm.eqTrans (congrFst join)).eqTrans unitReal
  exact .impE (GaussianPositiveAxisBound.bounded_iff_scalar_le x one one cx px (le_refl one)).andE₂
    (rationalLE_congr ez top compare)

/-- The sum of all residual drops starting at one is at most one. -/
theorem sumDrop_bounded_one_at (f : ℕ) (Q L : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] bounded (sumDropAt f Q one L) one one :=
  bounded_complement _ _ (GaussianRationalFiniteSum.sum_canonical (dropBodyAt f) L (pairT Q one))
    (sumDrop_positive_at f Q one L) (value_positive_at f Q (one+L))
    ((sum_telescope_at f Q one L hQ (le_refl one)).eqTrans (value_one_at f Q))

theorem value_bounded_one_at (f : ℕ) (Q N : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] bounded (valueAt f Q N) one one := by
  let L := pred N
  have eN : Γ ⊢[PRAAx] one+L ≐ N :=
    (add_comm _ _).eqTrans ((succ_eq_add_one L).eqSymm.eqTrans (Common.pos_of_one_le hN).eqSymm)
  have e : Γ ⊢[PRAAx] valueAt f Q (one+L) ≐ valueAt f Q N := by
    ipra_congr (valueAt f (var 0) (var 1) : PTm 2) with [.eqRefl Q,eN]
  have join : Γ ⊢[PRAAx] qadd (valueAt f Q N) (sumDropAt f Q one L) ≐ qone :=
    (qadd_commutative _ _).eqTrans ((qadd_congr (.eqRefl _) e.eqSymm).eqTrans
      ((sum_telescope_at f Q one L hQ (le_refl one)).eqTrans (value_one_at f Q)))
  exact bounded_complement _ _ (ofGaussian_canonical _ _ (denominator_positive_at f Q N))
    (value_positive_at f Q N) (sumDrop_positive_at f Q one L) join

theorem numerator_le_denominator_at (f : ℕ) (Q N : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le (numeratorAt f Q N) (denominatorAt f Q N) := by
  let P := numeratorAt f Q N
  let B := denominatorAt f Q N
  have hp := denominator_positive_at (Γ := Γ) f Q N
  have hc : Γ ⊢[PRAAx] ComplexLogarithmRemainder.normSq (radiusNumerator P) ≐ P*P := by
    apply deriveNat
    simp only [radiusNumerator,ComplexLogarithmRemainder.normSq_code,ZT.toZ_ofNat]
    ipra_simps
    ring
  have h := GaussianRationalMetric.bounded_to_cleared (valueAt f Q N) (radiusNumerator P) B one one
    hp (le_refl one) (radius_represents P B hp) (value_bounded_one_at f Q N hQ hN)
  exact Common.le_of_sq_le (le_congr ((by ipra_ring : Γ ⊢[PRAAx]
    (one*one)*ComplexLogarithmRemainder.normSq (radiusNumerator P) ≐
    ComplexLogarithmRemainder.normSq (radiusNumerator P)).eqTrans hc) (by ipra_ring) h)

def numerator (Q N : PTm n) : PTm n := gainNumerator Q (meshLength N Q)
def denominator (Q N : PTm n) : PTm n := gainDenominator Q (meshLength N Q)
def dropNumerator (Q N : PTm n) : PTm n :=
  monus (numerator Q N*denominator Q (succ N)) (numerator Q (succ N)*denominator Q N)
def dropDenominator (Q N : PTm n) : PTm n := denominator Q N*denominator Q (succ N)
def value (Q N : PTm n) : PTm n := radiusPoint (numerator Q N) (denominator Q N)
def dropValue (Q N : PTm n) : PTm n := radiusPoint (dropNumerator Q N) (dropDenominator Q N)
def dropBody : PTm 2 := dropValue (fstT (var 1)) (sndT (var 1)+var 0)
def sumDrop (Q N L : PTm n) : PTm n := sum dropBody L (pairT Q N)
def sumLaw (Q N L : PTm n) : Fm PTm n := qadd (sumDrop Q N L) (value Q (N+L)) ≐ value Q N

ipra_subst numerator [NonprincipalOuterExponentialTelescope.subst_gainNumerator,meshLength]
ipra_subst denominator [NonprincipalOuterExponentialTelescope.subst_gainDenominator,meshLength]
ipra_subst dropNumerator
ipra_subst dropDenominator
ipra_subst value [GaussianDominantPairAlgebra.subst_radiusPoint]
ipra_subst dropValue [GaussianDominantPairAlgebra.subst_radiusPoint]
ipra_subst sumDrop
ipra_subst sumLaw

theorem denominator_positive (Q N : PTm n) : Γ ⊢[PRAAx] le one (denominator Q N) :=
  denominator_positive_at 127 Q N

theorem numerator_succ (Q N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] numerator Q (succ N) ≐ numerator Q N*gainNumerator (Q*N) Q :=
  numerator_succ_at 127 Q N hN

theorem denominator_succ (Q N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] denominator Q (succ N) ≐ denominator Q N*gainDenominator (Q*N) Q :=
  denominator_succ_at 127 Q N hN

theorem cross_decreases (Q N : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le (numerator Q (succ N)*denominator Q N)
      (numerator Q N*denominator Q (succ N)) :=
  cross_decreases_at 127 Q N hQ hN

theorem drop_payment (Q N : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le (numerator Q N*denominator Q (succ N)) (num 257*N*dropNumerator Q N) :=
  by
  have h := drop_payment_at 127 Q N hQ hN
  exact le_congr (.eqRefl _)
    (congrMul (congrMul (by ipra_ring) (.eqRefl N)) (.eqRefl (dropNumerator Q N))) h

theorem drop_den_positive (Q N : PTm n) : Γ ⊢[PRAAx] le one (dropDenominator Q N) :=
  drop_den_positive_at 127 Q N

theorem value_succ_add_drop (Q N : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] qadd (value Q (succ N)) (dropValue Q N) ≐ value Q N :=
  value_succ_add_drop_at 127 Q N hQ hN

theorem value_positive (Q N : PTm n) : Γ ⊢[PRAAx] positive (value Q N) :=
  value_positive_at 127 Q N

theorem drop_positive (Q N : PTm n) : Γ ⊢[PRAAx] positive (dropValue Q N) :=
  drop_positive_at 127 Q N

theorem value_one (Q : PTm n) : Γ ⊢[PRAAx] value Q one ≐ qone :=
  value_one_at 127 Q

theorem drop_at (Q N i : PTm n) :
    Γ ⊢[PRAAx] inst2 dropBody i (pairT Q N) ≐ dropValue Q (N+i) :=
  drop_at_at 127 Q N i

theorem sum_telescope (Q N L : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] sumLaw Q N L :=
  sum_telescope_at 127 Q N L hQ hN

theorem sumDrop_positive (Q N L : PTm n) : Γ ⊢[PRAAx] positive (sumDrop Q N L) :=
  sumDrop_positive_at 127 Q N L

theorem sumDrop_bounded_one (Q L : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] bounded (sumDrop Q one L) one one :=
  sumDrop_bounded_one_at 127 Q L hQ

theorem value_bounded_one (Q N : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] bounded (value Q N) one one :=
  value_bounded_one_at 127 Q N hQ hN

theorem numerator_le_denominator (Q N : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le (numerator Q N) (denominator Q N) :=
  numerator_le_denominator_at 127 Q N hQ hN

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterGainDrop
