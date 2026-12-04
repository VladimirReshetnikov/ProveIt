import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Bounds.NonprincipalHarmonicExponentialBound
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowers

/-!
# Finite exponentials at scaled harmonic increments

Integer scaling raises a positive finite exponential bound to the same
integer power. The fractional remainder used at the outer Taylor
radius has a separate geometric bound at every harmonic step.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalScaledHarmonicExponential

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveRealArithmetic (positive positive_congr positive_embed positive_multiply positive_natural sign)
open GaussianPositiveExponentialProduct (positive_scalar_sum scalar_sum_submultiplicative)
open GaussianRationalHorner (canonical qadd qmul)
open GaussianRationalMetric (bounded bounded_of_same_denominator)
open GaussianRationalNaturalScale (natScale natScale_add natScale_as_product natScale_congr natScale_one_canonical
  natScale_zero natural_point_zero subst_natScale)
open GaussianRationalPolynomialExponential (scalarBody scalarSum)
open GaussianRationalReciprocal (bound_congr)
open RationalArgmin (rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (multiply)
open RationalCubeMidpoint (fraction fraction_negative_zero fraction_represents)
open RationalGaussianEmbedding (embed embed_canonical embed_from_representation native)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem fraction_sign (A B : PTm n) : Γ ⊢[PRAAx] sign (fraction A B) :=
  le_congr (fraction_negative_zero A B).eqSymm (.eqRefl _) (zero_le _)

private theorem fraction_congr {A B C D : PTm n} (hA : Γ ⊢[PRAAx] A ≐ C)
    (hB : Γ ⊢[PRAAx] B ≐ D) : Γ ⊢[PRAAx] fraction A B ≐ fraction C D :=
  RationalNonnegativePowers.fraction_congr hA hB

private theorem scalar_congr {u v : PTm n} (j : PTm n) (h : Γ ⊢[PRAAx] u ≐ v) :
    Γ ⊢[PRAAx] fstT (scalarSum u j) ≐ fstT (scalarSum v j) :=
  congrFst (GaussianRationalFiniteSum.sum_index_congr scalarBody (.eqRefl (succ j)) h)

private theorem scaled_positive (u r : PTm n) (hu : Γ ⊢[PRAAx] positive u) :
    Γ ⊢[PRAAx] positive (natScale r u) :=
  positive_congr (natScale_as_product r u).eqSymm (positive_multiply _ _ (positive_natural r) hu)

private def scalarOrder (u A B j : PTm n) : Fm PTm n :=
  rationalLE (fstT (scalarSum u j)) (fraction A B)

ipra_subst scalarOrder

private def scaledOrder (u A B j r : PTm n) : Fm PTm n :=
  scalarOrder (natScale r u) (pw A r) (pw B r) j

ipra_subst scaledOrder

private theorem scale_base (u A B j : PTm n) : Γ ⊢[PRAAx] scaledOrder u A B j zero := by
  have left : Γ ⊢[PRAAx] fstT (scalarSum (natScale zero u) j) ≐ fraction one one :=
    (scalar_congr j ((natScale_zero u).eqTrans natural_point_zero.eqSymm)).eqTrans
      (GaussianPositiveExponentialMajorant.value_at_zero j)
  have right := fraction_congr (pw_zero (Γ := Γ) A) (pw_zero B)
  exact rationalLE_congr left.eqSymm right.eqSymm (reflexive _)

private theorem scale_step (u A B j r : PTm n) (hu : Γ ⊢[PRAAx] positive u)
    (hc : Γ ⊢[PRAAx] canonical u) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] scalarOrder u A B j) (ih : Γ ⊢[PRAAx] scaledOrder u A B j r) :
    Γ ⊢[PRAAx] scaledOrder u A B j (succ r) := by
  let U := natScale r u
  have sumEq : Γ ⊢[PRAAx] natScale (succ r) u ≐ qadd U u :=
    (natScale_congr (succ_eq_add_one r) (.eqRefl u)).eqTrans
      ((natScale_add r one u).eqTrans
        (GaussianRationalSyntheticDivision.qadd_congr (.eqRefl U) (natScale_one_canonical u hc)))
  have left := rationalLE_congr (scalar_congr j sumEq).eqSymm (.eqRefl _)
    (scalar_sum_submultiplicative U u j (scaled_positive u r hu) hu)
  have comp := RationalAlgebra.multiply_monotone₂ _ _ _ _ (positive_scalar_sum u j hu).andE₂
    (fraction_sign (pw A r) (pw B r)) ih h
  have right : Γ ⊢[PRAAx] multiply (fraction (pw A r) (pw B r)) (fraction A B) ≐
      fraction (pw A (succ r)) (pw B (succ r)) :=
    (RationalNonnegativePowers.fraction_multiply _ _ _ _
      (GaussianFactorBudget.power_positive B r hB) hB).eqTrans
      (fraction_congr (pw_succ A r).eqSymm (pw_succ B r).eqSymm)
  exact transitive left (rationalLE_congr (.eqRefl _) right comp)

/-- Integer scaling of the input raises a positive finite exponential
majorant to the corresponding integral power. -/
theorem scaled_scalar_sum_order (u A B j r : PTm n) (hu : Γ ⊢[PRAAx] positive u)
    (hc : Γ ⊢[PRAAx] canonical u) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] rationalLE (fstT (scalarSum u j)) (fraction A B)) :
    Γ ⊢[PRAAx] rationalLE (fstT (scalarSum (natScale r u) j)) (fraction (pw A r) (pw B r)) := by
  let Δ := Γ.map Fm.shift
  let s (x : PTm n) := Syn.shift x
  have h' : Δ ⊢[PRAAx] scalarOrder (s u) (s A) (s B) (s j) := by
    have source : Γ ⊢[PRAAx] scalarOrder u A B j := h
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_scalarOrder] using source.shift
  have hu' : Δ ⊢[PRAAx] positive (s u) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,GaussianPositiveRealArithmetic.subst_positive] using hu.shift
  have hc' : Δ ⊢[PRAAx] canonical (s u) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,GaussianRationalHorner.subst_canonical] using hc.shift
  have hB' : Δ ⊢[PRAAx] le one (s B) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
      using hB.shift
  have all : Γ ⊢[PRAAx] .all (scaledOrder (s u) (s A) (s B) (s j) (var 0)) := by
    ipra_qfind (le_QF _ _) [subst_scaledOrder,s]
    · exact scale_base u A B j
    · exact scale_step _ _ _ _ _ hu'.wk hc'.wk hB'.wk h'.wk Prf.hyp0
  have hresult : Γ ⊢[PRAAx] scaledOrder u A B j r := by
    ipra_simpa_inst [subst_scaledOrder,s] using Prf.allE r all
  exact hresult

/-- The literal mesh logarithm, scaled by a natural, has finite
exponential bound `N^r` uniformly in the mesh and degree. -/
theorem mesh_log_scaled_scalar_sum_order (N Q j r : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hQ : Γ ⊢[PRAAx] le one Q) : Γ ⊢[PRAAx]
    rationalLE (fstT (scalarSum (natScale r (embed (GammaMeshRobinLogBridge.harmonicLog N Q))) j))
      (fraction (pw N r) one) :=
  rationalLE_congr (.eqRefl _) (fraction_congr (.eqRefl _) (pw_base_one r))
    (scaled_scalar_sum_order _ _ _ _ _ (NonprincipalHarmonicExponentialBound.mesh_log_positive N Q hN)
      (embed_canonical _) (le_refl one)
      (NonprincipalHarmonicExponentialBound.mesh_log_scalar_sum_order N Q j hN hQ))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalScaledHarmonicExponential
