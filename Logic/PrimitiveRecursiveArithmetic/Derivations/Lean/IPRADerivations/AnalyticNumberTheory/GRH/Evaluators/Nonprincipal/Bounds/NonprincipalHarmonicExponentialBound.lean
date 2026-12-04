import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.ComplexPhase
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalReciprocalExponentialBound
import IPRADerivations.Analysis.Exponential.PositiveAxis.GaussianPositiveExponentialMajorant
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveAxisBound
import IPRADerivations.Analysis.Series.Harmonic.GaussianHarmonicIntervalStep

/-!
# A telescoping finite bound at the actual mesh logarithm

At each harmonic increment 1/(r+1), the finite exponential increases
by at most (r+1)/r. The resulting telescope supplies a bound independent
of the Taylor cutoff and the logarithm mesh.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalHarmonicExponentialBound

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB)
open ComplexLogarithmRemainder (normSq normSq_code)
open GaussianHarmonicIntervalStep (harmonicPrefix prefix_positive prefix_succ prefix_zero)
open GaussianPositiveExponentialProduct (positive_scalar_sum scalar_sum_submultiplicative)
open GaussianPositiveRealArithmetic (positive positive_embed sign)
open GaussianRationalHorner (qadd positive_product)
open GaussianRationalMetric (bounded bounded_of_same_denominator)
open GaussianRationalPolynomialExponential (scalarSum scalarBody)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalCubeMidpoint (fraction fraction_represents fraction_negative_zero)
open RationalGaussianEmbedding (embed embed_canonical embed_from_representation native)
open RationalArithmetic (multiply)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem fraction_congr {a b A B : PTm n} (ha : Γ ⊢[PRAAx] a ≐ b)
    (hA : Γ ⊢[PRAAx] A ≐ B) : Γ ⊢[PRAAx] fraction a A ≐ fraction b B := by
  ipra_congr (fraction (var 0) (var 1) : PTm 2) with [ha,hA]

private theorem fraction_sign (a A : PTm n) : Γ ⊢[PRAAx] sign (fraction a A) :=
  le_congr (fraction_negative_zero a A).eqSymm (.eqRefl _) (zero_le _)

private theorem cancel_fraction (a Q : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] fraction (Q*a) Q ≐ fraction a one := by
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _
    (RationalNormalForm.normalize_well_formed _ _ hQ)
    (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
    (fraction_represents _ _ hQ) (fraction_represents _ _ (le_refl one)) hQ (le_refl one)
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat]
  ipra_simps
  ring

private theorem telescope_fraction (r Q : PTm n) (hr : Γ ⊢[PRAAx] le one r)
    (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] multiply (fraction r Q) (fraction (succ r) r) ≐ fraction (succ r) Q := by
  apply RationalFiniteSum.canonical_equal _ _ _ _ _ _ (RationalArithmetic.multiply_guard _ _)
    (RationalNormalForm.normalize_well_formed _ _ hQ)
    (RationalRepresentations.represents_multiply _ _ _ _ _ _
      (fraction_represents _ _ hQ) (fraction_represents _ _ hr))
    (fraction_represents _ _ hQ) (positive_product _ _ hQ hr) hQ
  apply ZT.derive
  simp only [ZT.toZ_mul,ZT.toZ_ofNat]
  ipra_simps
  ring

private theorem reciprocal_input_bound (r : PTm n) : Γ ⊢[PRAAx]
    bounded (embed (fraction one (succ r))) one (succ r) := by
  have hD := Common.one_le_succ (Γ := Γ) r
  have rep := embed_from_representation _ _ _ (fraction_represents one (succ r) hD)
  have norm : Γ ⊢[PRAAx] normSq (native (ZT.ofNat (one : PTm n))) ≐ one*one := by
    apply deriveNat
    simp only [native,normSq_code,ZT.toZ_ofNat]
    ipra_simps
    ring
  exact bounded_of_same_denominator hD rep
    (le_congr norm.eqSymm (.eqRefl _) (le_refl _))

private theorem scalar_congr {a b : PTm n} (j : PTm n) (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] fstT (scalarSum a j) ≐ fstT (scalarSum b j) :=
  congrFst (GaussianRationalFiniteSum.sum_index_congr scalarBody (.eqRefl (succ j)) h)

private def prefixOrder (Q L j k : PTm n) : Fm PTm n :=
  rationalLE (fstT (scalarSum (harmonicPrefix Q L k) j)) (fraction (Q+k) Q)

ipra_subst prefixOrder

private theorem telescope_base (Q L j : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] prefixOrder Q L j zero := by
  have left : Γ ⊢[PRAAx] fstT (scalarSum (harmonicPrefix Q L zero) j) ≐ fraction one one :=
    (scalar_congr j ((prefix_zero Q L).eqTrans GaussianRationalNaturalScale.natural_point_zero.eqSymm)).eqTrans
      (GaussianPositiveExponentialMajorant.value_at_zero j)
  have right : Γ ⊢[PRAAx] fraction (Q+zero) Q ≐ fraction one one :=
    (fraction_congr ((add_zero Q).eqTrans (Common.mul_one_right Q).eqSymm) (.eqRefl Q)).eqTrans
      (cancel_fraction one Q hQ)
  exact rationalLE_congr left.eqSymm right.eqSymm (reflexive _)

private theorem telescope_step (Q L j k : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hL : Γ ⊢[PRAAx] le (Q+succ k) L) (ih : Γ ⊢[PRAAx] prefixOrder Q L j k) :
    Γ ⊢[PRAAx] prefixOrder Q L j (succ k) := by
  let r := Q+k
  let u := harmonicPrefix Q L k
  let v := embed (fraction one (succ r))
  have hr := le_trans hQ (le_add_right Q k)
  have hv : Γ ⊢[PRAAx] positive v := positive_embed _ (fraction_sign _ _)
  have hvs := positive_scalar_sum v j hv
  have hvb := NonprincipalReciprocalExponentialBound.reciprocal_scalar_sum_bounded v r j hr
    (reciprocal_input_bound r)
  have hvo := (GaussianPositiveAxisBound.bounded_iff_scalar_le _ _ _
    (GaussianRationalFiniteSum.sum_canonical scalarBody (succ j) v) hvs hr).iffMp hvb
  have hmul := RationalAlgebra.multiply_monotone₂ _ _ _ _ hvs.andE₂ (fraction_sign r Q) ih hvo
  have hnext := prefix_succ Q L k (le_congr (add_succ Q k) (.eqRefl _) hL)
  have left := rationalLE_congr (scalar_congr j hnext).eqSymm (.eqRefl _)
    (scalar_sum_submultiplicative u v j (prefix_positive Q L k) hv)
  have right := (telescope_fraction r Q hr hQ).eqTrans
    (fraction_congr (add_succ Q k).eqSymm (.eqRefl _))
  exact transitive left (rationalLE_congr (.eqRefl _) right hmul)

private def telescopeLaw (Q L j k : PTm n) : Fm PTm n :=
  le (Q+k) L ⟶ prefixOrder Q L j k

ipra_subst telescopeLaw

private theorem finite_prefix_order (Q L j k : PTm n) (hQ : Γ ⊢[PRAAx] le one Q)
    (hL : Γ ⊢[PRAAx] le (Q+k) L) : Γ ⊢[PRAAx] prefixOrder Q L j k := by
  have hQ' : Γ.map Fm.shift ⊢[PRAAx] le one (Syn.shift Q) := by
    simpa only [Fm.shift,subst_le,Syn.shift,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
      using hQ.shift
  have all : Γ ⊢[PRAAx] .all (telescopeLaw (Syn.shift Q) (Syn.shift L) (Syn.shift j) (var 0)) := by
    ipra_qfind (⟨le_QF _ _,le_QF _ _⟩) [subst_telescopeLaw]
    · exact .impI (telescope_base Q L j hQ.wk)
    · refine .impI (telescope_step _ _ _ _ hQ'.wk.wk Prf.hyp0 ?_)
      exact Prf.hyp0.wk.impE (le_trans
        (le_congr (.eqRefl _) (add_succ _ _).eqSymm (le_succ_self _)) Prf.hyp0)
  have law : Γ ⊢[PRAAx] telescopeLaw Q L j k := by
    ipra_simpa_inst [subst_telescopeLaw] using Prf.allE k all
  exact law.impE hL

/-- The final fixed-factorial prefix is the original scheduled mesh logarithm. -/
theorem prefix_at_mesh (N Q : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] harmonicPrefix Q (Q*N) (monus (Q*N) Q) ≐
      embed (GammaMeshRobinLogBridge.harmonicLog N Q) := by
  have hQN : Γ ⊢[PRAAx] le Q (Q*N) :=
    le_congr (Common.mul_one_right Q) (.eqRefl _) (mul_le_mul_left Q hN)
  have e := eq_add_of_le hQN
  let F := fact (Q*N)
  let v := one * (Q+monus (Q*N) Q)
  let u := one * Q
  apply RationalGaussianEmbedding.embed_congr
  change Γ ⊢[PRAAx] RationalIntegerNormalization.normalize (⟨S v F,S u F⟩ : ZT n) F ≐
    RationalIntegerNormalization.normalize (⟨S (Q*N) F,S Q F⟩ : ZT n) F
  have left : Γ ⊢[PRAAx] S v F ≐ S (Q*N) F :=
    congrAp2 (sumF hB) ((one_mul _).eqTrans e.eqSymm) (.eqRefl F)
  have right : Γ ⊢[PRAAx] S u F ≐ S Q F :=
    congrAp2 (sumF hB) (one_mul Q) (.eqRefl F)
  exact (RationalIntegerNormalization.normalize_at (S v F) (S u F) F).eqSymm.eqTrans
    ((congrAp3 RationalIntegerNormalization.normalizeF left right (.eqRefl F)).eqTrans
      (RationalIntegerNormalization.normalize_at (S (Q*N) F) (S Q F) F))

/-- The actual scheduled mesh sample is a nonnegative real Gaussian rational. -/
theorem mesh_log_positive (N Q : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] positive (embed (GammaMeshRobinLogBridge.harmonicLog N Q)) :=
  GaussianPositiveRealArithmetic.positive_congr (prefix_at_mesh N Q hN) (prefix_positive _ _ _)

/-- Every finite scalar exponential sum at the actual scheduled harmonic
logarithm is bounded above by its positive integer argument. -/
theorem mesh_log_scalar_sum_order (N Q j : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hQ : Γ ⊢[PRAAx] le one Q) : Γ ⊢[PRAAx]
    rationalLE (fstT (scalarSum (embed (GammaMeshRobinLogBridge.harmonicLog N Q)) j)) (fraction N one) := by
  have hQN : Γ ⊢[PRAAx] le Q (Q*N) :=
    le_congr (Common.mul_one_right Q) (.eqRefl _) (mul_le_mul_left Q hN)
  have e := eq_add_of_le hQN
  have h := finite_prefix_order Q (Q*N) j (monus (Q*N) Q) hQ
    (le_congr e (.eqRefl _) (le_refl _))
  exact rationalLE_congr (scalar_congr j (prefix_at_mesh N Q hN))
    ((fraction_congr e.eqSymm (.eqRefl Q)).eqTrans (cancel_fraction N Q hQ)) h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalHarmonicExponentialBound
