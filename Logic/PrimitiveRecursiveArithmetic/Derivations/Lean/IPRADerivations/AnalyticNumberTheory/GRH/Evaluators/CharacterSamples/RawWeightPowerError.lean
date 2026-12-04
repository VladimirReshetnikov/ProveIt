import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticVariation
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianIntegerFractionPowers
import IPRADerivations.Algebra.PowerDifference

/-! # The b-th power of the literal root weight -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawWeightPowerError

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Algebra.PowerDifference (gd gd_le power_diff)
open ComplexLogarithmRemainder (oneCode scale normSq)
open GaussianRootAlgebra (equal equal_of_values equal_of_code equal_refl mul_equal re_scale im_scale
  re_one im_one re_mul im_mul re_sub im_sub)
open GaussianRationalHorner (ofGaussian represents represents_congr represents_rescale ofGaussian_represents
  positive_product)
open GaussianRationalMetric (bounded_of_same_denominator distanceBounded qsub_represents)
open GaussianRationalReciprocal (power)
open GaussianCoefficientNameBounds (unit unit_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private def realScaleLaw (w k : PTm n) : Fm PTm n :=
  equal (ComplexLogarithmRemainder.power (scale w oneCode) k) (scale (pw w k) oneCode)

ipra_subst realScaleLaw [ComplexLogarithmRemainder.subst_power]

private theorem real_scale_power (w k : PTm n) : Γ ⊢[PRAAx] realScaleLaw w k := by
  have all : Γ ⊢[PRAAx] .all (realScaleLaw (Syn.shift w) (var 0)) := by
    ipra_qfind (by simp [realScaleLaw, equal, ZT.eq, Fm.QF]) [subst_realScaleLaw]
    · unfold realScaleLaw
      apply GaussianRootAlgebra.equal_trans (equal_of_code (ComplexLogarithmRemainder.power_zero _))
      have h := natEq (pw_zero (Γ := Γ) w)
      apply equal_of_values <;> simp only [re_scale,im_scale,re_one,im_one,h,Q.mk_one,map_one] <;> ring
    · let W := Syn.shift w
      let i : PTm (n+1) := var 0
      show _ ⊢[PRAAx] realScaleLaw W (succ i)
      unfold realScaleLaw
      refine GaussianRootAlgebra.equal_trans
        (equal_of_code (ComplexLogarithmRemainder.power_succ _ _)) ?_
      refine GaussianRootAlgebra.equal_trans (mul_equal Prf.hyp0 (equal_refl _)) ?_
      have e : (realScaleLaw W i :: Γ.map Fm.shift) ⊢[PRAAx]
          scale (pw W i*W) oneCode ≐ scale (pw W (succ i)) oneCode := by
        ipra_congr (scale (var 0) oneCode : PTm 1) with [(pw_succ W i).eqSymm]
      refine GaussianRootAlgebra.equal_trans ?_ (equal_of_code e)
      apply equal_of_values
      · simp only [re_scale,im_scale,re_one,im_one,re_mul,Q.mk_mul,map_mul]
        ring
      · simp only [re_scale,im_scale,re_one,im_one,im_mul]
        ring
  simpa only [subst_realScaleLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE k

private theorem gap_bound (K a b N : PTm n) (hb : Γ ⊢[PRAAx] le one b) (hN : Γ ⊢[PRAAx] le one N) :
    let D := unit K
    let W := rootWeight K a b N
    let A := pw N a
    Γ ⊢[PRAAx] le (monus (pw D b) (pw W b*A)) (b*pw D (pred b)*A) := by
  let D := unit K
  let W := rootWeight K a b N
  let A := pw N a
  let G := gd (succ W) W b
  have hD : Γ ⊢[PRAAx] pw D b ≐ pw two (K*b) := pw_pow two K b
  have admissible : Γ ⊢[PRAAx] le (pw W b*A) (pw D b) :=
    le_congr (.eqRefl _) hD.eqSymm (rw_spec_le K a b N hb)
  refine (lt_or_eq_of_le (rw_le K a b N)).orE ?_ ?_
  · let Δ := lt W D :: Γ
    have hW : Δ ⊢[PRAAx] lt W D := Prf.hyp0
    have hbPred := Common.pos_of_one_le (Γ := Δ) hb.wk
    have hG : Δ ⊢[PRAAx] le G (b*pw D (pred b)) :=
      le_congr (congrAp2 (Algebra.PowerDifference.gdF) hbPred (.eqRefl _)).eqSymm
        (congrMul hbPred.eqSymm (.eqRefl _)) (gd_le (pred b) hW (le_of_lt hW))
    have upper : Δ ⊢[PRAAx] le (pw D b) (pw (succ W) b*A) :=
      le_of_lt (lt_congr hD.wk.eqSymm (.eqRefl _) (rw_spec_gt K a b N hW))
    have e : Δ ⊢[PRAAx] pw (succ W) b*A ≐ pw W b*A+G*A := by
      have pd := natEq (power_diff (Γ := Δ) (succ W) W b)
      apply deriveNat
      dsimp only [G]
      ipra_simps
      linear_combination Groth.ι (IPRA.Q.mk Δ A)*pd
    exact le_trans (Order.monus_le_of_le_add (le_congr (.eqRefl _) e upper))
      (mul_le_mul_right A hG)
  · let Δ := (W ≐ D) :: Γ
    have hW : Δ ⊢[PRAAx] W ≐ D := Prf.hyp0
    have hAD : Δ ⊢[PRAAx] le one A := pw_one_le hN.wk a
    have reverse : Δ ⊢[PRAAx] le (pw D b) (pw W b*A) :=
      le_congr ((Common.mul_one_right _).eqTrans (congrAp2 powF (.eqRefl _) hW)) (.eqRefl _)
        (mul_le_mul_left (pw W b) hAD)
    have eq := le_antisymm admissible.wk reverse
    exact le_congr ((congrMonus (.eqRefl _) eq).eqTrans (monus_self _)).eqSymm (.eqRefl _) (zero_le _)

/-- The b-th power of the literal rounded Gaussian weight differs from
the original reciprocal power N^-a by at most b/2^K in iPRA. -/
theorem weight_power_error (K a b N : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] distanceBounded (power (ComplexQuarticVariation.weight K a b N) b)
      (ofGaussian oneCode (pw N a)) b (unit K) := by
  let D := unit K
  let W := rootWeight K a b N
  let A := pw N a
  let B := pw D b
  let E := B*A
  let G := monus B (pw W b*A)
  let u := power (ComplexQuarticVariation.weight K a b N) b
  let v := ofGaussian oneCode A
  have hD := unit_positive (Γ := Γ) K
  have hA := pw_one_le hN a
  have hB := pw_one_le hD b
  have hE := positive_product B A hB hA
  have basic : Γ ⊢[PRAAx] represents u (scale (pw W b) oneCode) B :=
    represents_congr (.eqRefl _) (real_scale_power W b) (.eqRefl _)
      (GaussianIntegerFractionPowers.power_represents (scale W oneCode) D b hD)
  have ru := represents_rescale _ _ _ A basic
  have rv := represents_congr (.eqRefl _) (equal_refl _) (mul_comm A B)
    (represents_rescale v oneCode A B (ofGaussian_represents _ _ hA))
  have eqGap := natEq (eq_add_of_le (le_congr (.eqRefl _) (pw_pow two K b).eqSymm (rw_spec_le K a b N hb)))
  have diff : Γ ⊢[PRAAx] equal
      (GaussianRootAlgebra.sub (scale B oneCode) (scale A (scale (pw W b) oneCode))) (scale G oneCode) := by
    apply equal_of_values
    · simp only [re_sub,re_scale,re_one]
      dsimp only [B,D,A,W,G,unit]
      ipra_simps
      linear_combination eqGap
    · simp only [im_sub,im_scale,im_one]
      ring
  have rep := represents_congr (.eqRefl _) diff (.eqRefl _)
    (qsub_represents v u _ _ E hE rv ru)
  have sq := (ComplexLogarithmRemainder.normSq_scale (Γ := Γ) G oneCode).eqTrans
    ((congrMul (.eqRefl _) ComplexLogarithmRemainder.normSq_one).eqTrans (Common.mul_one_right _))
  have reverse : Γ ⊢[PRAAx] distanceBounded v u G E :=
    bounded_of_same_denominator hE rep (le_congr sq.eqSymm (.eqRefl _) (le_refl _))
  have pB : Γ ⊢[PRAAx] pw D (pred b)*D ≐ B :=
    (pw_succ D (pred b)).eqSymm.eqTrans (congrAp2 powF (Common.pos_of_one_le hb).eqSymm (.eqRefl _))
  have group : Γ ⊢[PRAAx] ((b*pw D (pred b)*A)*D) ≐ b*((pw D (pred b)*D)*A) := by
    ipra_ring
  have pay : Γ ⊢[PRAAx] le (G*D) (b*E) :=
    le_congr (.eqRefl _) (group.eqTrans (congrMul (.eqRefl _) (congrMul pB (.eqRefl _))))
      (mul_le_mul_right D (gap_bound K a b N hb hN))
  exact GaussianRationalDistanceOrder.distance_symmetric _ _ _ _ hD
    (GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ _ _ hE hD pay reverse)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawWeightPowerError
