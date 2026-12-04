import IPRADerivations.Analysis.Trigonometry.Arctangent.Cayley.Coordinates.GaussianArctangentCayleyValues
import IPRADerivations.Analysis.RationalArithmetic.Distances.GaussianRationalDistanceOrder
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifference
import IPRADerivations.Analysis.Exponential.Names.Evaluators.GaussianExponentialReference
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianReconstructionRoots

/-!
# Rational branch bounds for the Machin arctangent sums

The actual normalized difference of two samples on the positive
imaginary ray of height at most 12/5 has radius at most three once
the six-dyadic normalization error is small enough.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Analysis.CharacterMachinPhaseBounds

open_ipra
open ComplexLogarithmRemainder (scale normSq normSq_eval eval_re_code eval_im_code)
open GaussianArctangentCayleyValues (imaginaryCode)
open GaussianRationalHorner (qadd qzero represents represents_rescale represents_congr qadd_represents positive_product)
open GaussianRationalMetric (bounded distanceBounded bounded_difference_iff qsub)
open GaussianRationalDistanceOrder (distance_symmetric distance_radius_mono distance_triangle_same)
open GaussianRootAlgebra (equal_of_values equal_refl sub re_sub im_sub re_add im_add re_scale im_scale)
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open LeanProofs.IPRA.Foundations.FiniteHausdorff (sum_mono)

open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN)
open GaussianExponentialReference (unit_monotone)
open GaussianReconstructionRoots (distance_zero_iff)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- An actual Gaussian rational point on the positive imaginary axis with height at most A/B. -/
def RayBound (Γ : List (Fm PTm n)) (B q A : PTm n) : Prop :=
  ∃ a d : PTm n, (Γ ⊢[PRAAx] le one d) ∧ (Γ ⊢[PRAAx] represents q (scale a imaginaryCode) d) ∧
    (Γ ⊢[PRAAx] le (B*a) (A*d))

theorem rayBound_congr {B q r A : PTm n} (e : Γ ⊢[PRAAx] q ≐ r) (h : RayBound Γ B q A) :
    RayBound Γ B r A := by
  obtain ⟨a,d,hd,hq,hA⟩ := h
  exact ⟨a,d,hd,represents_congr e (equal_refl _) (.eqRefl _) hq,hA⟩

theorem rayBound_mono {B q A C : PTm n} (e : Γ ⊢[PRAAx] le A C) (h : RayBound Γ B q A) :
    RayBound Γ B q C := by
  obtain ⟨a,d,hd,hq,hA⟩ := h
  exact ⟨a,d,hd,hq,le_trans hA (le_mul_mono e (le_refl d))⟩

private theorem rescale_ray {q a d e : PTm n}
    (h : Γ ⊢[PRAAx] represents q (scale a imaginaryCode) d) :
    Γ ⊢[PRAAx] represents q (scale (a*e) imaginaryCode) (d*e) := by
  refine represents_congr (.eqRefl _) ?_ (.eqRefl _) (represents_rescale q _ d e h)
  apply equal_of_values <;> simp only [re_scale,im_scale] <;> ipra_simps <;> ring

theorem rayBound_add {B q r A C : PTm n} (hq : RayBound Γ B q A) (hr : RayBound Γ B r C) :
    RayBound Γ B (qadd q r) (A+C) := by
  obtain ⟨a,d,hd,hqa,hA⟩ := hq
  obtain ⟨c,e,he,hrc,hC⟩ := hr
  have hden := positive_product d e hd he
  have lhs := rescale_ray (e := e) hqa
  have rhs := represents_congr (.eqRefl _) (equal_refl _) (mul_comm e d) (rescale_ray (e := d) hrc)
  refine ⟨a*e+c*d,d*e,hden,represents_congr (.eqRefl _) ?_ (.eqRefl _)
    (qadd_represents _ _ _ _ _ hden lhs rhs),?_⟩
  · apply equal_of_values <;> simp only [re_add,im_add,re_scale,im_scale] <;> ipra_simps <;> ring
  · exact le_congr (by ipra_ring) (by ipra_ring)
      (sum_mono (le_mul_mono hA (le_refl e)) (le_mul_mono hC (le_refl d)))

private theorem ray_distance_of_le (q r a c d A B : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (hB : Γ ⊢[PRAAx] le one B)
    (hq : Γ ⊢[PRAAx] represents q (scale a imaginaryCode) d)
    (hr : Γ ⊢[PRAAx] represents r (scale c imaginaryCode) d)
    (hle : Γ ⊢[PRAAx] le c a) (hA : Γ ⊢[PRAAx] le (B*a) (A*d)) :
    Γ ⊢[PRAAx] distanceBounded q r A B := by
  let k := monus a c
  have hk : Γ ⊢[PRAAx] a ≐ c+k := eq_add_of_le hle
  have hka := le_congr (.eqRefl _) hk.eqSymm (le_add_left k c)
  have hn : Γ ⊢[PRAAx] normSq (sub (scale a imaginaryCode) (scale c imaginaryCode)) ≐ k*k := by
    have eq := natEq hk
    apply deriveNat
    rw [normSq_eval]
    simp only [re_sub,im_sub,re_scale,im_scale,imaginaryCode,eval_re_code,eval_im_code,ZT.toZ_ofNat]
    ipra_simps
    rw [eq]
    ring
  apply (bounded_difference_iff q r _ _ d A B hd hB hq hr).iffMpr
  exact le_congr ((by ipra_ring : Γ ⊢[PRAAx] (B*k)*(B*k) ≐ (B*B)*(k*k)).eqTrans
    (congrMul (.eqRefl _) hn.eqSymm)) (by ipra_ring)
    (sq_le_sq (le_trans (le_mul_mono (le_refl B) hka) hA))

theorem rayBound_distance {B q r A : PTm n} (hB : Γ ⊢[PRAAx] le one B)
    (hq : RayBound Γ B q A) (hr : RayBound Γ B r A) :
    Γ ⊢[PRAAx] distanceBounded q r A B := by
  obtain ⟨a,d,hd,hqa,hA⟩ := hq
  obtain ⟨c,e,he,hrc,hC⟩ := hr
  have hden := positive_product d e hd he
  have lhs := rescale_ray (e := e) hqa
  have rhs := represents_congr (.eqRefl _) (equal_refl _) (mul_comm e d) (rescale_ray (e := d) hrc)
  have capL : Γ ⊢[PRAAx] le (B*(a*e)) (A*(d*e)) :=
    le_congr (by ipra_ring) (by ipra_ring) (le_mul_mono hA (le_refl e))
  have capR : Γ ⊢[PRAAx] le (B*(c*d)) (A*(d*e)) :=
    le_congr (by ipra_ring) (by ipra_ring) (le_mul_mono hC (le_refl d))
  exact .orE (le_total (c*d) (a*e))
    (ray_distance_of_le q r _ _ _ _ _ hden.wk hB.wk lhs.wk rhs.wk Prf.hyp0 capL.wk)
    (distance_symmetric r q A B hB.wk
      (ray_distance_of_le r q _ _ _ _ _ hden.wk hB.wk rhs.wk lhs.wk Prf.hyp0 capR.wk))

private theorem one_le_five : Γ ⊢[PRAAx] le one (num 5) := by ipra_le 4

/-- A radius bound for the actual difference-name program at all queries from four onwards. -/
theorem normalized_difference_radius (f g : PR 2) (x y p : PTm n)
    (hp : Γ ⊢[PRAAx] le (num 4) p)
    (hf : Γ ⊢[PRAAx] pointCN f x) (hg : Γ ⊢[PRAAx] pointCN g y)
    (hx : RayBound Γ (num 5) (ap2 f p x) (num 12))
    (hy : RayBound Γ (num 5) (ap2 g p y) (num 12)) :
    Γ ⊢[PRAAx] bounded (ap2 (GaussianNamedDifference.nameF f g) p
      (GaussianNamedDifference.data x y)) (num 3) one := by
  let u := unit p
  let q := ap2 (GaussianNamedDifference.nameF f g) p (GaussianNamedDifference.data x y)
  let r := qsub (ap2 f p x) (ap2 g p y)
  have hU := unit_positive (Γ := Γ) p
  have hden := positive_product (num 5) u one_le_five hU
  have hn : Γ ⊢[PRAAx] distanceBounded q r (num 6) u :=
    GaussianNamedDifference.sample_error f g x y p hf hg
  have hraw : Γ ⊢[PRAAx] bounded r (num 12) (num 5) :=
    rayBound_distance one_le_five hx hy
  have hzero := (distance_zero_iff r (num 12) (num 5) one_le_five).iffMpr hraw
  have hq : Γ ⊢[PRAAx] distanceBounded q r (num 30) (num 5*u) :=
    distance_radius_mono _ _ _ _ _ _ hU hden (by ipra_le 0) hn
  have hr : Γ ⊢[PRAAx] distanceBounded r qzero (num 12*u) (num 5*u) :=
    distance_radius_mono _ _ _ _ _ _ one_le_five hden (by ipra_le 0) hzero
  have hu : Γ ⊢[PRAAx] le (num 10) u := le_trans
    (by ipra_le 6 : Γ ⊢[PRAAx] le (num 10) (num 16))
    (le_congr (pw_numeral 2 4) (.eqRefl _) (unit_monotone hp))
  have hbudget : Γ ⊢[PRAAx] le ((num 30+num 12*u)*one) (num 3*(num 5*u)) := by
    ipra_le 3*sl hu
  apply (distance_zero_iff q (num 3) one (le_refl _)).iffMp
  exact distance_radius_mono _ _ _ _ _ _ hden (le_refl _) hbudget
    (distance_triangle_same _ _ _ _ _ _ hden hq hr)

end LeanProofs.IPRA.Analysis.CharacterMachinPhaseBounds
