import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.RetainedUnitDiskPowerTangent
import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianRationalFiniteGeometric

/-! # Finite geometric primitive and its exact first-order increment estimate -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedGeometricPrimitive

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (oneCode scale normSq_one)
open GaussianRationalHorner (qzero qadd qmul qmul_canonical canonical canonical_unique ofGaussian
  ofGaussian_canonical ofGaussian_represents qmul_represents represents_congr positive_product)
open GaussianRationalMetric (qsub distanceBounded bounded bounded_of_same_denominator)
open GaussianRationalReciprocal (power power_canonical subst_power qone qone_represents_scaled bound_congr)
open GaussianRationalNaturalScale (naturalPoint natural_point_represents natScale_as_product)
open GaussianRationalFiniteSum (sum sum_zero sum_succ)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteGeometric (geometricSum)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianRationalRoundedPower (distance_mul_left_one multiplication_difference)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open GaussianRationalCoefficientScaling (qmul_add)
open RetainedUnitDiskPowerTangent (tangent remainder power_tangent_bound)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private def fraction (j : PTm n) : PTm n := ofGaussian oneCode (succ j)
private def term (u j : PTm n) : PTm n := qmul (fraction j) (power u (succ j))
private def body : PTm 2 := term (var 1) (var 0)

/-- The finite primitive with coefficients 1/(j+1), evaluated in the
contracting rational disk coordinate. -/
def primitive (u N : PTm n) : PTm n := sum body N u

ipra_subst fraction
ipra_subst term
ipra_subst primitive

private theorem term_at (u j : PTm n) : inst2 body j u = term u j := by
  simp only [inst2,body,subst_term,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem primitive_succ (u j : PTm n) :
    Γ ⊢[PRAAx] primitive u (succ j) ≐ qadd (primitive u j) (term u j) := by
  simpa only [primitive,term_at] using GaussianRationalFiniteSum.sum_succ (Γ := Γ) body j u

private theorem geometric_succ (u j : PTm n) :
    Γ ⊢[PRAAx] geometricSum u (succ j) ≐ qadd (geometricSum u j) (power u j) := by
  have e : inst2 GaussianRationalFiniteGeometric.body j u = power u j := by
    simp only [inst2,GaussianRationalFiniteGeometric.body,subst_power,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
  simpa only [geometricSum,e] using GaussianRationalFiniteSum.sum_succ (Γ := Γ) GaussianRationalFiniteGeometric.body j u

private theorem fraction_unit (j : PTm n) : Γ ⊢[PRAAx] bounded (fraction j) one one := by
  let t := succ j
  have ht : Γ ⊢[PRAAx] le one t := Common.one_le_succ j
  have a : Γ ⊢[PRAAx] bounded (fraction j) one t :=
    bounded_of_same_denominator ht (ofGaussian_represents oneCode t ht)
      (le_congr normSq_one.eqSymm (one_mul one).eqSymm (le_refl one))
  exact bounded_radius_mono _ _ _ _ _ ht (le_refl _) (mul_le_mul_left one ht) a

private theorem fraction_inverse (j : PTm n) :
    Γ ⊢[PRAAx] qmul (fraction j) (naturalPoint (succ j)) ≐ qone := by
  let t := succ j
  have ht : Γ ⊢[PRAAx] le one t := Common.one_le_succ j
  have raw := qmul_represents (fraction j) (naturalPoint t) oneCode (scale t oneCode) t one ht (le_refl _)
    (ofGaussian_represents oneCode t ht) (natural_point_represents t)
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (ComplexLogarithmRemainder.mul oneCode (scale t oneCode)) (scale t oneCode) := by
    apply GaussianRootAlgebra.equal_of_values <;>
    simp only [GaussianRootAlgebra.re_mul,GaussianRootAlgebra.im_mul,GaussianRootAlgebra.re_scale,
      GaussianRootAlgebra.im_scale,GaussianRootAlgebra.re_one,GaussianRootAlgebra.im_one] <;> ring
  exact canonical_unique _ _ _ t (qmul_canonical _ _) GaussianRationalSyntheticDivision.qone_canonical ht
    (represents_congr (.eqRefl _) e (Common.mul_one_right t) raw) (qone_represents_scaled t)

private theorem divide_tangent (u v j : PTm n) :
    Γ ⊢[PRAAx] qmul (fraction j) (tangent u v j) ≐ qmul (qsub v u) (power u j) := by
  let c := fraction j
  let d := qsub v u
  let z := power u j
  let m := naturalPoint (succ j)
  have step : Γ ⊢[PRAAx] qmul c (qmul m z) ≐ z :=
    (qmul_associative c m z).eqSymm.eqTrans
      ((qmul_congr (fraction_inverse j) (.eqRefl z)).eqTrans
        ((qmul_commutative qone z).eqTrans (qmul_one_right z (power_canonical u j))))
  exact (qmul_congr (.eqRefl c) (qmul_congr (.eqRefl d) (natScale_as_product (succ j) z))).eqTrans
    ((qmul_associative c d _).eqSymm.eqTrans
      ((qmul_congr (qmul_commutative c d) (.eqRefl _)).eqTrans
        ((qmul_associative d c (qmul m z)).eqTrans (qmul_congr (.eqRefl d) step))))

theorem term_increment (u v j A D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (huc : Γ ⊢[PRAAx] canonical u) (hvc : Γ ⊢[PRAAx] canonical v)
    (hu : Γ ⊢[PRAAx] bounded u one one) (hv : Γ ⊢[PRAAx] bounded v one one)
    (h : Γ ⊢[PRAAx] distanceBounded v u A D) :
    Γ ⊢[PRAAx] distanceBounded (qsub (term v j) (term u j)) (qmul (qsub v u) (power u j))
      ((succ j)*(succ j)*(A*A)) (D*D) := by
  let c := fraction j
  have d := positive_product _ _ hD hD
  have e := (qsub_congr (multiplication_difference (Γ := Γ) c (power v (succ j)) (power u (succ j)))
    (divide_tangent u v j).eqSymm).eqTrans
      (multiplication_difference c (qsub (power v (succ j)) (power u (succ j))) (tangent u v j))
  have q := power_tangent_bound u v j A D hD huc hvc hu hv h
  exact bound_congr e.eqSymm (one_mul _) (.eqRefl _)
    (GaussianRationalReciprocal.bounded_product_one_left d (fraction_unit j) q)

def law (u v N A D : PTm n) : Fm PTm n :=
  distanceBounded (qsub (primitive v N) (primitive u N)) (qmul (qsub v u) (geometricSum u N))
    (N*(N*N)*(A*A)) (D*D)

ipra_subst law [GaussianRationalFiniteGeometric.subst_geometricSum]

private theorem zero_case (u v A D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] law u v zero A D := by
  have e : Γ ⊢[PRAAx] qsub (primitive v zero) (primitive u zero) ≐ qzero :=
    (qsub_congr (GaussianRationalFiniteSum.sum_zero body v) (GaussianRationalFiniteSum.sum_zero body u)).eqTrans (GaussianCoefficientNormOrder.qsub_self qzero)
  have f : Γ ⊢[PRAAx] qmul (qsub v u) (geometricSum u zero) ≐ qzero :=
    (qmul_congr (.eqRefl _) (GaussianRationalFiniteSum.sum_zero GaussianRationalFiniteGeometric.body u)).eqTrans
      (GaussianRationalSyntheticDivision.qmul_zero_right _)
  exact distance_congr e.eqSymm f.eqSymm (by ipra_ring) (.eqRefl _)
    (GaussianRationalPowerDifference.distance_refl_zero qzero (D*D) (positive_product _ _ hD hD))

private theorem step_case (u v N A D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (huc : Γ ⊢[PRAAx] canonical u) (hvc : Γ ⊢[PRAAx] canonical v)
    (hu : Γ ⊢[PRAAx] bounded u one one) (hv : Γ ⊢[PRAAx] bounded v one one)
    (h : Γ ⊢[PRAAx] distanceBounded v u A D) (ih : Γ ⊢[PRAAx] law u v N A D) :
    Γ ⊢[PRAAx] law u v (succ N) A D := by
  let δ := qsub v u
  have d := positive_product _ _ hD hD
  have e := (qsub_congr (primitive_succ (Γ := Γ) v N) (primitive_succ u N)).eqTrans
    (GaussianNameArithmetic.sum_difference (primitive v N) (primitive u N) (term v N) (term u N))
  have f := (qmul_congr (.eqRefl δ) (geometric_succ (Γ := Γ) u N)).eqTrans (qmul_add δ _ _)
  have er := term_increment u v N A D hD huc hvc hu hv h
  have joined := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ d ih er
  apply distance_congr e.eqSymm f.eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianRationalDistanceOrder.distance_radius_mono_same d ?_ joined)
  ipra_le (2*𝔞 N^2+𝔞 N)*𝔞 A^2

/-- Uniform finite primitive increment estimate, paid by the squared
mesh displacement and an explicit cubic degree bound. -/
theorem primitive_increment (u v N A D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (huc : Γ ⊢[PRAAx] canonical u) (hvc : Γ ⊢[PRAAx] canonical v)
    (hu : Γ ⊢[PRAAx] bounded u one one) (hv : Γ ⊢[PRAAx] bounded v one one)
    (h : Γ ⊢[PRAAx] distanceBounded v u A D) :
    Γ ⊢[PRAAx] law u v N A D := by
  have all : Γ ⊢[PRAAx] .all (law (Syn.shift u) (Syn.shift v) (var 0) (Syn.shift A) (Syn.shift D)) := by
    ipra_qfind [subst_law]
    · exact zero_case u v A D hD
    · exact step_case _ _ _ _ _ (Order.shift_one_le hD).wk
        (by simpa only [Fm.shift,Syn.shift,GaussianRationalHorner.subst_canonical] using huc.shift.wk)
        (by simpa only [Fm.shift,Syn.shift,GaussianRationalHorner.subst_canonical] using hvc.shift.wk)
        (by simpa only [Syn.shift,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
          (GaussianRationalMetric.shift_bounded_one hu).wk)
        (by simpa only [Syn.shift,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
          (GaussianRationalMetric.shift_bounded_one hv).wk)
        (GaussianRationalMetric.shift_distanceBounded h).wk Prf.hyp0
  simpa only [subst_law,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE N

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedGeometricPrimitive
