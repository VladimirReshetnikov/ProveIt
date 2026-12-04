import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorPoleDefect
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Outer.NonprincipalOuterGainDyadicRate
import IPRADerivations.Analysis.Series.Telescoping.GaussianRationalParameterTelescope

/-! The actual adjacent pole defects sum to the same weighted Taylor
suffix and its two pole endpoints. The gain drops pay this sum at a
single explicit dyadic cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 160000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorPoleTail

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianRationalHorner (canonical qadd qmul)
open GaussianRationalMetric (bounded qsub qnegative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr qadd_sub_cancel)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)
open GaussianRationalSumAlgebra (qadd_associative qadd_swap_tail)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalFiniteSum (multiplyBody sum_multiply)
open GaussianRationalParameterTelescope (forward forward_at forward_sum)
open GaussianPositiveRadiusFiniteSum (rowBounds boundBy)
open NonprincipalOuterGainDrop
  (numeratorAt denominatorAt denominator_positive_at dropBodyAt dropValueAt dropNumeratorAt dropDenominatorAt drop_den_positive_at sumDropAt)
open NonprincipalOuterGainDyadicRate (gain_bound_at sum_drop_dyadic_bound_at blockWidth subst_blockWidth)
open NonprincipalTaylorWideWeight (radiusNumerator radiusNumeratorAt)
open PrincipalTaylorPoleDefect (boundary slope defect defect_drop_at)
open PrincipalTaylorPoleLinear (weightedCoefficient coefficient_gain_at)
open PrincipalTaylorBoundaryWeight (bareBoundary)
open PrincipalTaylorHarmonicIncrement (input)
open GammaEulerConstantName (mesh mesh_positive)
open GaussianScalarExponentialDiagonal (coefficient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst bareBoundary [subst_radiusPoint]
ipra_subst input [QuarticTaylorCoefficientProgram.subst_negativeLog]
ipra_subst weightedCoefficient [subst_radiusPoint]
ipra_subst boundary
ipra_subst PrincipalTaylorPoleDefect.slope [subst_radiusPoint]
ipra_subst defect [subst_slope]

def data (p a z H j : PTm n) : PTm n := pairT (pairT p a) (pairT z (pairT H j))

ipra_subst data

private def rowArgs (i d : PTm n) : Fin 5 → PTm n :=
  ![fstT (fstT d), sndT (fstT d), fstT (sndT d), fstT (sndT (sndT d))+i, sndT (sndT (sndT d))]

private def body (f : PTm 5) : PTm 2 := Syn.subst (rowArgs (var 0) (var 1)) f

private theorem body_at (f : PTm 5) (p a z H j i : PTm n) :
    Γ ⊢[PRAAx] inst2 (body f) i (data p a z H j) ≐ Syn.subst ![p,a,z,H+i,j] f := by
  unfold body inst2
  rw [Syn.subst_subst]
  apply Prf.eqCongr
  intro k
  fin_cases k
  · simpa [rowArgs,data,Syn.subst_var] using (congrFst (fst_pair (pairT p a) (pairT z (pairT H j)))).eqTrans (fst_pair p a)
  · simpa [rowArgs,data,Syn.subst_var] using (congrSnd (fst_pair (pairT p a) (pairT z (pairT H j)))).eqTrans (snd_pair p a)
  · simpa [rowArgs,data,Syn.subst_var] using (congrFst (snd_pair (pairT p a) (pairT z (pairT H j)))).eqTrans (fst_pair z (pairT H j))
  · have e := (congrSnd (snd_pair (Γ := Γ) (pairT p a) (pairT z (pairT H j)))).eqTrans (snd_pair z (pairT H j))
    simpa [rowArgs,data,Syn.subst_var] using congrAdd ((congrFst e).eqTrans (fst_pair H j)) (.eqRefl i)
  · have e := (congrSnd (snd_pair (Γ := Γ) (pairT p a) (pairT z (pairT H j)))).eqTrans (snd_pair z (pairT H j))
    simpa [rowArgs,data,Syn.subst_var] using (congrSnd e).eqTrans (snd_pair H j)

private def boundaryBody : PTm 2 :=
  body (boundary (var 0) (succ (succ (var 1))) (var 2) (var 3) (succ (var 4)))

def slopeBody : PTm 2 :=
  body (slope (var 0) (var 1) (var 2) (var 3) (var 4))

private def defectBody : PTm 2 :=
  body (defect (var 0) (var 1) (var 2) (var 3) (var 4))

def suffix (p a z H L j : PTm n) : PTm n := GaussianRationalFiniteSum.sum slopeBody L (data p a z H j)

private theorem boundary_at (p a z H j i : PTm n) :
    Γ ⊢[PRAAx] inst2 boundaryBody i (data p a z H j) ≐ boundary p (succ (succ a)) z (H+i) (succ j) := by
  have read : Syn.subst ![p,a,z,H+i,j] (boundary (var 0) (succ (succ (var 1))) (var 2) (var 3) (succ (var 4))) =
      boundary p (succ (succ a)) z (H+i) (succ j) := by
    rw [subst_boundary]
    rfl
  rw [← read]
  exact body_at _ p a z H j i

theorem slope_at (p a z H j i : PTm n) :
    Γ ⊢[PRAAx] inst2 slopeBody i (data p a z H j) ≐ slope p a z (H+i) j := by
  have read : Syn.subst ![p,a,z,H+i,j] (slope (var 0) (var 1) (var 2) (var 3) (var 4)) = slope p a z (H+i) j := by
    rw [subst_slope]
    rfl
  rw [← read]
  exact body_at _ p a z H j i

private theorem defect_at (p a z H j i : PTm n) :
    Γ ⊢[PRAAx] inst2 defectBody i (data p a z H j) ≐ defect p a z (H+i) j := by
  have read : Syn.subst ![p,a,z,H+i,j] (defect (var 0) (var 1) (var 2) (var 3) (var 4)) = defect p a z (H+i) j := by
    rw [subst_defect]
    rfl
  rw [← read]
  exact body_at _ p a z H j i

private theorem boundary_congr (p a z j : PTm n) {N M : PTm n} (h : Γ ⊢[PRAAx] N ≐ M) :
    Γ ⊢[PRAAx] boundary p (succ (succ a)) z N (succ j) ≐ boundary p (succ (succ a)) z M (succ j) := by
  ipra_congr (boundary (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl _, .eqRefl _, .eqRefl _, h, .eqRefl _]

private theorem row_sum (p a z H j i : PTm n) :
    Γ ⊢[PRAAx] inst2 defectBody i (data p a z H j) ≐
      inst2 (GaussianRationalFiniteSum.addBody (forward boundaryBody) slopeBody) i (data p a z H j) := by
  let A := succ (succ a)
  let y := data p a z H j
  let b := boundary p A z (H+i) (succ j)
  let c := boundary p A z (succ (H+i)) (succ j)
  let w := slope p a z (H+i) j
  have above := (boundary_at (Γ := Γ) p a z H j (succ i)).eqTrans (boundary_congr p a z j (add_succ H i))
  have diff : Γ ⊢[PRAAx] inst2 (forward boundaryBody) i y ≐ qsub c b := by
    rw [forward_at]
    exact qsub_congr above (boundary_at p a z H j i)
  have read : Γ ⊢[PRAAx] defect p a z (H+i) j ≐ qadd (qsub c b) w :=
    qadd_swap_tail c w (qnegative b)
  rw [GaussianRationalFiniteSum.inst2_addBody]
  exact (defect_at p a z H j i).eqTrans (read.eqTrans (qadd_congr diff.eqSymm (slope_at p a z H j i).eqSymm))

private theorem defect_sum (p a z H L j : PTm n) :
    let A := succ (succ a)
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum defectBody L (data p a z H j) ≐
      qadd (qsub (boundary p A z (H+L) (succ j)) (boundary p A z H (succ j))) (suffix p a z H L j) := by
  let x := data p a z H j
  let f := forward boundaryBody
  have equal : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum defectBody L x ≐ GaussianRationalFiniteSum.sum (GaussianRationalFiniteSum.addBody f slopeBody) L x := by
    refine GaussianRationalFiniteSum.sum_congr_bounded defectBody (GaussianRationalFiniteSum.addBody f slopeBody) L x x ?_
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift L) :: Γ.map Fm.shift
    simpa only [Δ,x,f,Syn.shift,subst_data] using
      row_sum (Γ := Δ) (Syn.shift p) (Syn.shift a) (Syn.shift z) (Syn.shift H) (Syn.shift j) (var 0)
  have end₀ := (boundary_at (Γ := Γ) p a z H j zero).eqTrans (boundary_congr p a z j (add_zero H))
  have end₁ := boundary_at (Γ := Γ) p a z H j L
  exact equal.eqTrans ((GaussianRationalFiniteSum.sum_add f slopeBody L x).eqTrans
    (qadd_congr ((forward_sum boundaryBody L x).eqTrans (qsub_congr end₁ end₀)) (.eqRefl _)))

/-- At the explicit cutoff 2^(257 s), the full literal positive-degree
pole suffix and its boundary change cost at most 1028 A² / 2^s. -/
theorem pole_suffix_bound_at (f : ℕ) (p a z H L j s : PTm n)
    (hf : Γ ⊢[PRAAx] le one (num f))
    (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded z (radiusNumeratorAt f (succ a)) (succ (num f)))
    (hH : Γ ⊢[PRAAx] le (unit (blockWidth f*s)) H) :
    let A := succ (succ a)
    Γ ⊢[PRAAx] bounded
      (qadd (qsub (boundary p A z (H+L) (succ j)) (boundary p A z H (succ j))) (suffix p a z H L j))
      ((num 4*blockWidth f)*A*A) (unit s) := by
  let A := succ (succ a)
  let Q := mesh p
  let C := (num 4*blockWidth f)*A*A
  let x := data p a z H j
  let y := pairT Q H
  let r := radiusPoint C one
  let R := qmul r (sumDropAt f Q H L)
  have posH : Γ ⊢[PRAAx] le one H := le_trans (unit_positive _) hH
  have rows : Γ ⊢[PRAAx] rowBounds defectBody (multiplyBody (dropBodyAt f)) L x (pairT r y) := by
    refine .allI (.impI ?_)
    let t (v : PTm n) : PTm (n+1) := Syn.shift v
    let i : PTm (n+1) := var 0
    let Δ := lt i (t L) :: Γ.map Fm.shift
    let m := t H+i
    let q := mesh (t p)
    let u := succ (succ (t a))
    let c := (num 4*blockWidth f)*u*u
    let Y := dropDenominatorAt f q m
    let G := dropNumeratorAt f q m
    have hm : Δ ⊢[PRAAx] le one m := le_trans (Order.shift_one_le posH).wk (le_add_right _ _)
    have hz' : Δ ⊢[PRAAx] bounded (t z) (radiusNumeratorAt f (succ (t a))) (succ (num f)) := by
      simpa only [Δ,t,Syn.shift,Fm.shift,GaussianRationalMetric.subst_bounded,
        NonprincipalTaylorWideWeight.subst_radiusNumeratorAt,ConciseIPRA.PTm.subst_succ,PTm.subst_num] using hz.shift.wk
    have hc' : Δ ⊢[PRAAx] canonical (t z) := by
      simpa only [Δ,t,Syn.shift,Fm.shift,GaussianRationalHorner.subst_canonical] using hc.shift.wk
    have hf' : Δ ⊢[PRAAx] le one (num f) := by
      simpa only [Δ,Syn.shift,Fm.shift,subst_le,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,
        PTm.subst_num] using hf.shift.wk
    have value := defect_drop_at f (t p) (t a) (t z) m (t j) hf' hm hc' hz'
    let lhs := defect (t p) (t a) (t z) m (t j)
    let rhs := qmul (radiusPoint c one) (dropValueAt f q m)
    have denom := drop_den_positive_at (Γ := Δ) f q m
    have read : Δ ⊢[PRAAx] rhs ≐ radiusPoint (c*G) Y :=
      (GaussianDominantPairAlgebra.radius_multiply c one G Y (le_refl _) denom).eqTrans
        (GaussianDominantPairAlgebra.radius_congr (.eqRefl _) (one_mul _))
    have rep : Δ ⊢[PRAAx] RationalArithmetic.represents (fstT (radiusPoint (c*G) Y)) (ZT.ofNat (c*G)) Y := by
      apply GaussianRationalHorner.scalar_congr (.eqRefl _) _ (.eqRefl _)
        (GaussianDominantPairAlgebra.radius_represents (c*G) Y denom).andE₁
      apply ZT.derive
      simp only [GaussianDominantPairAlgebra.radiusNumerator,ComplexLogarithmRemainder.eval_re_code]
    have major := GaussianPositiveRadiusFiniteSum.from_representation lhs _ _ _ denom
      (GaussianPositiveExponentialTermBound.actual_positive_fraction _ _ denom) rep value
    have right := (GaussianRationalFiniteSum.multiply_body_at (Γ := Δ) (dropBodyAt f) (radiusPoint c one) i (pairT q (t H))).eqTrans
      (qmul_congr (.eqRefl _) (NonprincipalOuterGainDrop.drop_at_at f q (t H) i))
    have left := defect_at (Γ := Δ) (t p) (t a) (t z) (t H) (t j) i
    simpa only [Δ,t,Syn.shift,x,y,r,C,A,Q,i,c,q,u,subst_data,subst_pairT,subst_radiusPoint,GammaEulerConstantName.subst_mesh,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,PTm.subst_mul,PTm.subst_num,subst_blockWidth,one] using
      GaussianPositiveRadiusFiniteSum.bound_congr left.eqSymm (right.eqTrans read).eqSymm major
  have bound := GaussianPositiveRadiusFiniteSum.sum_bound _ _ _ _ _ rows
  have rhs : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum (multiplyBody (dropBodyAt f)) L (pairT r y) ≐ R :=
    sum_multiply (dropBodyAt f) r L y
  have actual : Γ ⊢[PRAAx] boundBy (GaussianRationalFiniteSum.sum defectBody L x) R :=
    GaussianPositiveRadiusFiniteSum.bound_congr (.eqRefl _) rhs bound
  have total : Γ ⊢[PRAAx] bounded R C (unit s) :=
    bound_congr (.eqRefl _) (Common.mul_one_right C) (.eqRefl _)
      (bounded_product_one_left (unit_positive s) (radius_bounded C one (le_refl _))
        (sum_drop_dyadic_bound_at f Q s H L (mesh_positive p) hH))
  have order := (GaussianPositiveAxisBound.bounded_iff_scalar_le R C (unit s)
    (GaussianRationalHorner.qmul_canonical _ _) actual.andE₁ (unit_positive s)).iffMp total
  have pay := GaussianPositiveRadiusFiniteSum.enlarge_radius _ _ _ C (unit s) zero one actual (unit_positive s)
    (le_refl _) (RationalCubeMidpoint.fraction_represents C (unit s) (unit_positive s))
    (RationalValueBounds.upper_of_order _ _ zero one order)
  have norm : Γ ⊢[PRAAx] C*one+zero*unit s ≐ C := by ipra_ring
  exact bound_congr (defect_sum p a z H L j) norm (Common.mul_one_right _) pay

private theorem slope_congr (p a z j : PTm n) {N M : PTm n} (h : Γ ⊢[PRAAx] N ≐ M) :
    Γ ⊢[PRAAx] slope p a z N j ≐ slope p a z M j := by
  ipra_congr (slope (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [.eqRefl _, .eqRefl _, .eqRefl _, h, .eqRefl _]

private theorem shift_suffix (p a z H L j : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum (shiftBody slopeBody) L (data p a z H j) ≐
      suffix p a z (succ H) L j := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ L _ _ (.allI (.impI ?_))
  let t (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let Δ := lt i (t L) :: Γ.map Fm.shift
  have e : Δ ⊢[PRAAx] t H+succ i ≐ succ (t H)+i :=
    (add_succ _ _).eqTrans (succ_add _ _).eqSymm
  have l := (slope_at (Γ := Δ) (t p) (t a) (t z) (t H) (t j) (succ i)).eqTrans
    (slope_congr (t p) (t a) (t z) (t j) e)
  have r := slope_at (Γ := Δ) (t p) (t a) (t z) (succ (t H)) (t j) i
  simpa only [Δ,t,i,Syn.shift,subst_data,ConciseIPRA.PTm.subst_succ,inst2_shiftBody]
    using l.eqTrans r.eqSymm

/-- Change the exact slope indices from H through H+L−1 to the
original H+1 through H+L suffix. -/
theorem suffix_shift (p a z H L j : PTm n) :
    Γ ⊢[PRAAx] suffix p a z (succ H) L j ≐
      qadd (suffix p a z H L j) (qsub (slope p a z (H+L) j) (slope p a z H j)) := by
  let x := data p a z H j
  let V := slope p a z (H+L) j
  let U := slope p a z H j
  let S := suffix p a z H L j
  let T := suffix p a z (succ H) L j
  have row₀ := (slope_at (Γ := Γ) p a z H j zero).eqTrans (slope_congr p a z j (add_zero H))
  have first : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum slopeBody (succ L) x ≐ qadd U T :=
    (GaussianRationalFiniteSum.sum_shift_first slopeBody L x).eqTrans
      (qadd_congr row₀ (shift_suffix p a z H L j))
  have last : Γ ⊢[PRAAx] GaussianRationalFiniteSum.sum slopeBody (succ L) x ≐ qadd S V :=
    (GaussianRationalFiniteSum.sum_succ slopeBody L x).eqTrans
      (qadd_congr (.eqRefl _) (slope_at p a z H j L))
  exact (qadd_sub_cancel U T (GaussianRationalFiniteSum.sum_canonical _ _ _)).eqSymm.eqTrans
    ((qsub_congr (first.eqSymm.eqTrans last) (.eqRefl _)).eqTrans (qadd_associative _ _ _))

private theorem endpoint_cap_at (f : ℕ) (p a z N j s : PTm n)
    (hf : Γ ⊢[PRAAx] le one (num f))
    (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded z (radiusNumeratorAt f (succ a)) (succ (num f)))
    (hN : Γ ⊢[PRAAx] le (unit (blockWidth f*s)) N) :
    let A := succ (succ a)
    Γ ⊢[PRAAx] bounded (slope p a z N j) (two*A) (unit s) := by
  let A := succ (succ a)
  let m := succ a
  let Q := mesh p
  let G := numeratorAt f Q N
  let D := denominatorAt f Q N
  have hD : Γ ⊢[PRAAx] le one D := denominator_positive_at f Q N
  have hU := unit_positive (Γ := Γ) s
  have hpos := le_trans (unit_positive (Γ := Γ) _) hN
  have h128 : Γ ⊢[PRAAx] le one (succ (num f) : PTm n) := Common.one_le_succ (num f)
  have narrow : Γ ⊢[PRAAx] le (radiusNumeratorAt f m*one) (A*succ (num f)) :=
    le_of_eq_add (d := one) (by unfold radiusNumeratorAt A m; ipra_ring)
  have hzA : Γ ⊢[PRAAx] bounded z A one :=
    GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ h128 (le_refl _) narrow hz
  have cap (k : PTm n) : Γ ⊢[PRAAx] bounded (weightedCoefficient p A z N k) one (unit s) :=
    GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hD hU
      (le_congr (mul_comm _ _) (one_mul _).eqSymm (gain_bound_at f Q s N (mesh_positive p) hN))
      (coefficient_gain_at f p m z N k hf hc hz hpos)
  have e₁ := bound_congr (.eqRefl _) (Common.mul_one_right m) (.eqRefl _)
    (bounded_product_one_left hU (radius_bounded m one (le_refl _)) (cap (succ j)))
  have e₂ := bound_congr (.eqRefl _) (Common.mul_one_right A) (.eqRefl _)
    (bounded_product_one_left hU hzA (cap j))
  have cost : Γ ⊢[PRAAx] le (m+A) (two*A) :=
    le_congr (.eqRefl _) (by dsimp only [A,m]; ipra_ring) (add_le_add_right A (le_succ_self m))
  exact GaussianCoefficientNameBounds.bounded_radius_mono_same hU cost
    (GaussianRationalPowerDifference.bounded_sum_same _ _ _ _ _ hU e₁ e₂)

/-- The pole cutoff bound for the original positive-index Taylor
suffix, with its boundary terms at H and H+L. -/
theorem original_pole_suffix_bound_at (f : ℕ) (p a z H L j s : PTm n)
    (hf : Γ ⊢[PRAAx] le one (num f))
    (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded z (radiusNumeratorAt f (succ a)) (succ (num f)))
    (hH : Γ ⊢[PRAAx] le (unit (blockWidth f*s)) H) :
    let A := succ (succ a)
    Γ ⊢[PRAAx] bounded
      (qadd (qsub (boundary p A z (H+L) (succ j)) (boundary p A z H (succ j))) (suffix p a z (succ H) L j))
      ((num 4*blockWidth f)*A*A+num 4*A) (unit s) := by
  let A := succ (succ a)
  let U := unit s
  let C := (num 4*blockWidth f)*A*A
  let F := qsub (boundary p A z (H+L) (succ j)) (boundary p A z H (succ j))
  let E := qsub (slope p a z (H+L) j) (slope p a z H j)
  let S := suffix p a z H L j
  have hU : Γ ⊢[PRAAx] le one U := unit_positive s
  have hL := le_trans hH (le_add_right H L)
  have first : Γ ⊢[PRAAx] bounded (qadd F S) C U := pole_suffix_bound_at f p a z H L j s hf hc hz hH
  have last : Γ ⊢[PRAAx] bounded E (two*A+two*A) U :=
    GaussianRationalPowerDifference.bounded_sum_same _ _ _ _ _ hU
      (endpoint_cap_at f p a z (H+L) j s hf hc hz hL)
      (GaussianRationalReciprocal.bounded_negative _ _ _ hU (endpoint_cap_at f p a z H j s hf hc hz hH))
  have read : Γ ⊢[PRAAx] qadd F (suffix p a z (succ H) L j) ≐ qadd (qadd F S) E :=
    (qadd_congr (.eqRefl _) (suffix_shift p a z H L j)).eqTrans (qadd_associative _ _ _).eqSymm
  change Γ ⊢[PRAAx] bounded (qadd F (suffix p a z (succ H) L j)) (C+num 4*A) U
  exact bound_congr read.eqSymm (by ipra_ring) (.eqRefl _)
    (GaussianRationalPowerDifference.bounded_sum_same _ _ _ _ _ hU first last)

theorem pole_suffix_bound (p a z H L j s : PTm n)
    (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded z (radiusNumerator (succ a)) (num 128))
    (hH : Γ ⊢[PRAAx] le (unit (num 257*s)) H) :
    let A := succ (succ a)
    Γ ⊢[PRAAx] bounded
      (qadd (qsub (boundary p A z (H+L) (succ j)) (boundary p A z H (succ j))) (suffix p a z H L j))
      (num 1028*A*A) (unit s) := by
  let A := succ (succ a)
  have h : Γ ⊢[PRAAx] le (unit (blockWidth 127*s)) H :=
    le_congr (congrAp2 powF (by change Γ ⊢[PRAAx] num 257*s ≐ succ (two*succ (num 127))*s; ipra_ring)
      (.eqRefl two)) (.eqRefl _) hH
  have factor : Γ ⊢[PRAAx] num 4*blockWidth 127 ≐ (num 1028 : PTm n) := by
    change Γ ⊢[PRAAx] num 4*succ (two*succ (num 127)) ≐ num 1028
    ipra_ring
  exact bound_congr (.eqRefl _) (congrMul (congrMul factor (.eqRefl A)) (.eqRefl A)) (.eqRefl _)
    (pole_suffix_bound_at 127 p a z H L j s (Common.one_le_succ (num 126)) hc hz h)

theorem original_pole_suffix_bound (p a z H L j s : PTm n)
    (hc : Γ ⊢[PRAAx] canonical z)
    (hz : Γ ⊢[PRAAx] bounded z (radiusNumerator (succ a)) (num 128))
    (hH : Γ ⊢[PRAAx] le (unit (num 257*s)) H) :
    let A := succ (succ a)
    Γ ⊢[PRAAx] bounded
      (qadd (qsub (boundary p A z (H+L) (succ j)) (boundary p A z H (succ j))) (suffix p a z (succ H) L j))
      (num 1028*A*A+num 4*A) (unit s) := by
  let A := succ (succ a)
  have h : Γ ⊢[PRAAx] le (unit (blockWidth 127*s)) H :=
    le_congr (congrAp2 powF (by change Γ ⊢[PRAAx] num 257*s ≐ succ (two*succ (num 127))*s; ipra_ring)
      (.eqRefl two)) (.eqRefl _) hH
  have factor : Γ ⊢[PRAAx] num 4*blockWidth 127 ≐ (num 1028 : PTm n) := by
    change Γ ⊢[PRAAx] num 4*succ (two*succ (num 127)) ≐ num 1028
    ipra_ring
  exact bound_congr (.eqRefl _) (congrAdd (congrMul (congrMul factor (.eqRefl A)) (.eqRefl A)) (.eqRefl (num 4*A))) (.eqRefl _)
    (original_pole_suffix_bound_at 127 p a z H L j s (Common.one_le_succ (num 126)) hc hz h)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorPoleTail
