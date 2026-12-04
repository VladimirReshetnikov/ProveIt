import IPRADerivations.Analysis.Trigonometry.Arctangent.PartialSums.GaussianArctangentPartialQuadrature

/-! # A finite centering bound on the native at-one arctangent quadrature -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedArctangentAtOneCenter

open_ipra
open LeanProofs.IPRA.Analysis
open ComplexLogarithmRemainder (code normSq normSq_code scale oneCode eval_re_code eval_im_code)
open GaussianRootAlgebra (equal equal_of_values re_one im_one re_scale im_scale re_mul im_mul re_sub im_sub)
open GaussianRationalHorner (qmul qmul_canonical qmul_represents ofGaussian ofGaussian_represents
  ofGaussian_canonical canonical_unique represents_congr positive_product)
open GaussianRationalMetric (qsub qsub_represents distanceBounded bounded_of_cleared)
open GaussianRationalNaturalScale (naturalPoint natural_point_represents natScale_as_product)
open GaussianRationalSyntheticDivision (rescale_to)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalRiemannRefinement (termsDistance sum_distance constantBody constant_entry constant_sum)
open GaussianRationalFiniteSum (sum sum_index_congr)
open GaussianArctangentCayleyValues (imaginaryCode imaginaryPoint denominator denominator_positive)
open GaussianArctangentCayleyStep (increment incrementCode)
open GaussianArctangentPartialQuadrature (observation rowBody row_at observation_source prefix_as_sum mesh_positive sample)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

def rowCenter (K : PTm n) : PTm n := ofGaussian imaginaryCode K

ipra_subst rowCenter [imaginaryCode, ComplexLogarithmRemainder.subst_code, ZT.subst, ZT.ofNat]

private theorem center_sum (K : PTm n) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] sum constantBody K (rowCenter K) ≐ (imaginaryPoint : PTm n) := by
  let z := imaginaryCode (n := n)
  have p := qmul_represents (naturalPoint K) (rowCenter K) (scale K oneCode) z one K (le_refl one) hK
    (natural_point_represents (Γ := Γ) K) (ofGaussian_represents z K hK)
  have e : Γ ⊢[PRAAx] equal (ComplexLogarithmRemainder.mul (scale K oneCode) z) (scale K z) := by
    apply equal_of_values <;> simp only [re_mul,im_mul,re_scale,im_scale,re_one,im_one] <;> ring
  have h := canonical_unique _ _ (scale K z) K (qmul_canonical _ _) (ofGaussian_canonical _ _ (le_refl one)) hK
    (represents_congr (.eqRefl _) e (one_mul K) p)
    (rescale_to (ofGaussian z one) z one K K (ofGaussian_represents _ _ (le_refl one)) (one_mul K))
  exact (constant_sum (Γ := Γ) (rowCenter K) K).eqTrans
    ((natScale_as_product K (rowCenter K)).eqTrans h)

theorem row_near_center (K j : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hj : Γ ⊢[PRAAx] le j K) :
    Γ ⊢[PRAAx] distanceBounded (increment K j) (rowCenter K) one K := by
  let d := denominator K j
  let E := K*d
  let m := monus (K*K) (j*j)
  let R := code (ZT.ofNat zero) (ZT.ofNat m)
  let A := scale K (incrementCode K)
  let B := scale d imaginaryCode
  have hd := denominator_positive K j hK
  have hE := positive_product _ _ hK hd
  have ri := rescale_to (increment K j) (incrementCode K) d K E (ofGaussian_represents _ _ hd) (mul_comm _ _)
  have rc := rescale_to (rowCenter K) imaginaryCode K d E (ofGaussian_represents _ _ hK) (.eqRefl E)
  have rep := qsub_represents _ _ A B E hE ri rc
  have hs := Common.mul_le_mul hj hj
  have e : Γ ⊢[PRAAx] equal (GaussianRootAlgebra.sub A B) R := by
    apply equal_of_values
    · simp only [A,B,R,re_sub,re_scale,incrementCode,imaginaryCode,eval_re_code,ZT.toZ_ofNat]
      ipra_simps
      ring
    · simp only [A,B,R,im_sub,im_scale,incrementCode,imaginaryCode,eval_im_code,ZT.toZ_ofNat]
      have eq := natEq (eq_add_of_le hs)
      simp only [Q.mk_add,Q.mk_mul,map_add,map_mul] at eq
      unfold d denominator
      ipra_simps
      linear_combination eq
  have norm : Γ ⊢[PRAAx] normSq R ≐ m*m := by
    apply deriveNat
    dsimp only [R]
    rw [normSq_code,ZT.toZ_ofNat,ZT.toZ_ofNat]
    ipra_simps
    ring
  have hm : Γ ⊢[PRAAx] le m d := le_trans (Common.monus_le_self _ _) (le_add_right _ _)
  have paid := mul_le_mul_left (K*K) (Common.mul_le_mul hm hm)
  exact bounded_of_cleared _ _ E one K hE hK (represents_congr (.eqRefl _) e (.eqRefl _) rep)
    (le_congr (congrMul (.eqRefl _) norm.eqSymm) (by unfold E; ipra_ring) paid)

/-- The native quadrature at one stays within one of the imaginary unit
at every positive mesh. This bound fixes its exponential branch. -/
theorem observation_near_center (K : PTm n) (hK : Γ ⊢[PRAAx] le one K) :
    Γ ⊢[PRAAx] distanceBounded (observation one one K) (imaginaryPoint : PTm n) one one := by
  have rows : Γ ⊢[PRAAx] termsDistance rowBody constantBody K K (rowCenter K) one K := by
    refine .allI (.impI ?_)
    simpa only [Syn.shift,subst_rowCenter,GaussianArctangentPartialQuadrature.row_at,constant_entry,
      ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero] using
      row_near_center (Syn.shift K) (var 0) (Order.shift_one_le hK).wk (le_of_lt Prf.hyp0)
  have total := sum_distance rowBody constantBody K K (rowCenter K) one K hK rows
  have e : Γ ⊢[PRAAx] observation one one K ≐ sum rowBody K K :=
    (prefix_as_sum (one*K) (one*K) _ (observation_source one K (le_refl _) hK) (le_refl _)).eqTrans
      (sum_index_congr _ (one_mul K) (one_mul K))
  exact GaussianRationalDistanceOrder.distance_radius_mono _ _ _ _ _ _ hK (le_refl one)
    (le_congr (by ipra_ring) (by ipra_ring) (le_refl K))
    (distance_congr e.eqSymm (center_sum K hK) (.eqRefl _) (.eqRefl _) total)

theorem sample_near_center (p : PTm n) :
    Γ ⊢[PRAAx] distanceBounded (sample p one one) (imaginaryPoint : PTm n) one one :=
  observation_near_center _ (mesh_positive p)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedArctangentAtOneCenter
