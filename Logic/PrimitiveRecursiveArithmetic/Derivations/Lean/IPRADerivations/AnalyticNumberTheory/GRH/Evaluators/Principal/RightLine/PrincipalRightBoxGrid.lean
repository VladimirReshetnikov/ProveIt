import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalApproximantBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticBoxCover

/-!
# Finite principal grid for the exact right-hand box

The rectangular mesh contains the exact rational left edge. At each
tested vertex the concrete corrected partial sum pays the difference
from the actual principal regularization. Its Cauchy derivative cap
pays the remaining distance from a vertex to a point of the box.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightBoxGrid

open Complex Metric Set DirichletCharacter
open ComplexQuarticBoxCover (InBox left)
open PrincipalApproximantBounds (principalPartial principalPartial_error_le derivativeCap
  norm_principal_derivative_le)

def truncationBase (q H D : ℕ) : ℕ := 8*q*(H+4)*(H+5)*D
def truncation (q H D : ℕ) : ℕ := (truncationBase q H D)^2

def meshBase (q H D : ℕ) : ℕ := 8*D*derivativeCap q H
def denominator (q L H D : ℕ) : ℕ := meshBase q H D*(16*L)
def first (q L H D : ℕ) : ℕ := meshBase q H D*(8*L+1)

noncomputable def vertex (S H i j : ℕ) : ℂ := ⟨(i : ℝ)/S,(j : ℝ)/S-H⟩

/-- The finite vertex checks on the explicit principal approximant. -/
def GridCertified (q L H D : ℕ) : Prop :=
  let S := denominator q L H D
  ∀ i : Fin (4*S+1), ∀ j : Fin (2*H*S+1), first q L H D ≤ i.val →
    1/(D : ℝ) ≤ ‖principalPartial q (truncation q H D) (vertex S H i.val j.val)‖

private theorem half_le_left (L : ℕ) : 1/2 ≤ left L := by
  unfold left
  have h : 0 ≤ (1 : ℝ)/(16*(L : ℝ)) := by positivity
  linarith

private theorem gridFloor (S : ℕ) (hs : 0 < (S : ℝ)) (x : ℝ) (hx : 0 ≤ x) :
    (⌊(S : ℝ)*x⌋₊ : ℝ)/S ≤ x ∧ x ≤ (⌊(S : ℝ)*x⌋₊ : ℝ)/S+1/S := by
  constructor
  · exact (div_le_iff₀ hs).2 (by rw [_root_.mul_comm x]; exact Nat.floor_le (mul_nonneg hs.le hx))
  · rw [← add_div]
    exact (le_div_iff₀ hs).2 (by rw [_root_.mul_comm x]; exact (Nat.lt_floor_add_one ((S : ℝ)*x)).le)

private theorem norm_box {L H : ℕ} {z : ℂ} (hz : InBox L H z) : ‖z‖ ≤ (H : ℝ)+4 := by
  have hpos : 0 ≤ z.re := by linarith [(half_le_left L).trans hz.1]
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  rw [abs_of_nonneg hpos]
  linarith [hz.2.1,hz.2.2]

/-- Rounding down chooses a tested vertex within two grid units. -/
theorem exists_near_vertex (q L H D : ℕ) [NeZero q] (hL : 0 < L) (hD : 0 < D)
    {z : ℂ} (hz : InBox L H z) :
    let S := denominator q L H D
    ∃ i : Fin (4*S+1), ∃ j : Fin (2*H*S+1), first q L H D ≤ i.val ∧
      InBox L H (vertex S H i.val j.val) ∧ ‖z-vertex S H i.val j.val‖ ≤ 2/(S : ℝ) := by
  let S := denominator q L H D
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hS : 0 < S := by unfold S denominator meshBase derivativeCap; positivity
  have hs : 0 < (S : ℝ) := Nat.cast_pos.2 hS
  have hLeft : (S : ℝ)*left L = (first q L H D : ℕ) := by
    unfold S denominator left first
    push_cast
    have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp
    ring
  have hx : 0 ≤ z.re := by linarith [(half_le_left L).trans hz.1]
  have hy := abs_le.1 hz.2.2
  have hy₀ : 0 ≤ z.im+(H : ℝ) := by linarith [hy.1]
  have hF : (first q L H D : ℝ) ≤ (S : ℝ)*z.re := by
    rw [← hLeft]
    exact mul_le_mul_of_nonneg_left hz.1 hs.le
  have hi₀ : first q L H D ≤ ⌊(S : ℝ)*z.re⌋₊ := Nat.le_floor hF
  have hi₁ : ⌊(S : ℝ)*z.re⌋₊ ≤ 4*S := Nat.floor_le_of_le (by
    push_cast
    rw [_root_.mul_comm (4 : ℝ)]
    exact mul_le_mul_of_nonneg_left hz.2.1 hs.le)
  have hj₁ : ⌊(S : ℝ)*(z.im+(H : ℝ))⌋₊ ≤ 2*H*S := Nat.floor_le_of_le (by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hy.2 hs.le])
  let i : Fin (4*S+1) := ⟨_,Nat.lt_succ_of_le hi₁⟩
  let j : Fin (2*H*S+1) := ⟨_,Nat.lt_succ_of_le hj₁⟩
  let w := vertex S H i.val j.val
  have wr : w.re = (i.val : ℝ)/S := rfl
  have wi : w.im = (j.val : ℝ)/S-(H : ℝ) := rfl
  have dx₁ : w.re ≤ z.re := by rw [wr]; exact (gridFloor S hs z.re hx).1
  have dx₂ : z.re ≤ w.re+1/S := by rw [wr]; exact (gridFloor S hs z.re hx).2
  have dy₁ : w.im ≤ z.im := by rw [wi]; linarith [(gridFloor S hs (z.im+H) hy₀).1]
  have dy₂ : z.im ≤ w.im+1/S := by rw [wi]; linarith [(gridFloor S hs (z.im+H) hy₀).2]
  have wL : left L ≤ w.re := by
    rw [wr]
    apply (le_div_iff₀ hs).2
    rw [_root_.mul_comm (left L),hLeft]
    exact_mod_cast hi₀
  have wB : InBox L H w := by
    refine ⟨wL,dx₁.trans hz.2.1,abs_le.2 ⟨?_,dy₁.trans hy.2⟩⟩
    rw [wi]
    linarith [show 0 ≤ (j.val : ℝ)/S by positivity]
  refine ⟨i,j,hi₀,wB,(Complex.norm_le_abs_re_add_abs_im (z-w)).trans ?_⟩
  rw [Complex.sub_re,Complex.sub_im,abs_of_nonneg (sub_nonneg.mpr dx₁),abs_of_nonneg (sub_nonneg.mpr dy₁)]
  calc
    _ ≤ 1/(S : ℝ)+1/S := add_le_add (sub_le_iff_le_add'.2 dx₂) (sub_le_iff_le_add'.2 dy₂)
    _ = _ := by ring

/-- One explicit truncation length pays a quarter of the requested
margin uniformly on the right box. -/
theorem principal_partial_box_error (q L H D : ℕ) [NeZero q] (hD : 0 < D)
    {z : ℂ} (hz : InBox L H z) :
    ‖principalPartial q (truncation q H D) z-LFunctionTrivChar₁ q z‖ ≤ 1/(4*(D : ℝ)) := by
  let B : ℝ := (H : ℝ)+4
  let N := truncation q H D
  let A : ℝ := truncationBase q H D
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hA : 0 < A := by unfold A truncationBase; positivity
  have hD' : (0 : ℝ) < D := Nat.cast_pos.2 hD
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hN : 0 < N := by unfold N truncation truncationBase; positivity
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : (0 : ℝ) < N := zero_lt_one.trans_le hN'
  have hσ : (1/2 : ℝ) ≤ z.re := (half_le_left L).trans hz.1
  have hz₀ : 0 < z.re := (by norm_num : (0 : ℝ) < 1/2).trans_le hσ
  have hB := norm_box hz
  have hsub : ‖z-1‖ ≤ B+1 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith only [hB])
  have hroot : ((N : ℕ) : ℝ)^(-(1/2) : ℝ) = A⁻¹ := by
    rw [Real.rpow_neg hN₀.le, ← Real.sqrt_eq_rpow]
    have h : (N : ℝ) = A^2 := by unfold N A truncation; push_cast; rfl
    rw [h,Real.sqrt_sq hA.le]
  have hp : (N : ℝ)^(-z.re)/z.re ≤ A⁻¹/(1/2) := by
    refine (div_le_div_of_nonneg_right ?_ hz₀.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hσ)
    rw [← hroot]
    exact Real.rpow_le_rpow_of_exponent_le hN' (by linarith)
  have hcoeff : ‖z-1‖*‖z‖ ≤ (B+1)*B := mul_le_mul hsub hB (norm_nonneg _) (by positivity)
  refine (principalPartial_error_le q N hN hz₀).trans ?_
  calc
    _ ≤ (q : ℝ)*((B+1)*B*(A⁻¹/(1/2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hcoeff hp (by positivity) (by positivity)) hq'.le
    _ = _ := by
      have hAeq : A = 8*(q : ℝ)*B*(B+1)*(D : ℝ) := by
        unfold A truncationBase B
        push_cast
        ring
      rw [hAeq]
      field_simp [hq'.ne', hD'.ne', show B ≠ 0 by positivity, show B+1 ≠ 0 by positivity]
      ring

/-- The Cauchy cap provides a modulus of continuity on the convex box. -/
theorem principal_box_change (q L H : ℕ) [NeZero q] {z w : ℂ}
    (hz : InBox L H z) (hw : InBox L H w) :
    ‖LFunctionTrivChar₁ q z-LFunctionTrivChar₁ q w‖ ≤ (derivativeCap q H : ℝ)*‖z-w‖ := by
  let U := {x : ℂ | InBox L H x}
  have hv₁ : Convex ℝ {x : ℂ | x.re ∈ Icc (left L) 4} :=
    (convex_Icc _ _).linear_preimage (Complex.reCLM : ℂ →ₗ[ℝ] ℝ)
  have hv₂ : Convex ℝ {x : ℂ | x.im ∈ Icc (-(H : ℝ)) H} :=
    (convex_Icc _ _).linear_preimage (Complex.imCLM : ℂ →ₗ[ℝ] ℝ)
  have hU : Convex ℝ U := by
    have he : U = {x : ℂ | x.re ∈ Icc (left L) 4} ∩ {x : ℂ | x.im ∈ Icc (-(H : ℝ)) H} := by
      ext x
      simp only [U,InBox,mem_setOf_eq,mem_inter_iff,mem_Icc,abs_le]
      tauto
    rw [he]
    exact hv₁.inter hv₂
  refine hU.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => ((differentiable_LFunctionTrivChar₁ q x).hasDerivAt).hasDerivWithinAt)
    (fun x hx => ?_) hw hz
  exact norm_principal_derivative_le q H (by linarith [(half_le_left L).trans hx.1]) hx.2.1
    (hx.2.2.trans (by linarith))

/-- Each checked finite vertex margin transfers to the actual
regularized principal function everywhere on the box. -/
theorem principal_box_margin_of_vertices (q L H D : ℕ) [NeZero q] (hL : 0 < L) (hD : 0 < D)
    (V : ℂ → ℂ) (heval : ∀ w, InBox L H w →
      ‖V w-LFunctionTrivChar₁ q w‖ ≤ 1/(4*(D : ℝ)))
    (hc : let S := denominator q L H D
      ∀ i : Fin (4*S+1), ∀ j : Fin (2*H*S+1), first q L H D ≤ i.val →
        1/(D : ℝ) ≤ ‖V (vertex S H i.val j.val)‖) {z : ℂ} (hz : InBox L H z) :
    1/(2*(D : ℝ)) ≤ ‖LFunctionTrivChar₁ q z‖ := by
  let S := denominator q L H D
  obtain ⟨i,j,hi,hw,hdist⟩ := exists_near_vertex q L H D hL hD hz
  let w := vertex S H i.val j.val
  have hcert : 1/(D : ℝ) ≤ ‖V w‖ := hc i j hi
  have he := heval w hw
  have hd := principal_box_change q L H hz hw
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hD' : (0 : ℝ) < D := Nat.cast_pos.2 hD
  have hcap : (0 : ℝ) < derivativeCap q H := by unfold derivativeCap; positivity
  have hS : (0 : ℝ) < S := by unfold S denominator meshBase derivativeCap; positivity
  have hcomp : 8*(D : ℝ)*(derivativeCap q H : ℝ) ≤ S := by
    have hn : 8*D*derivativeCap q H ≤ S := by
      unfold S denominator meshBase
      exact Nat.le_mul_of_pos_right _ (by positivity)
    exact_mod_cast hn
  have hbudget : (derivativeCap q H : ℝ)*(2/(S : ℝ)) ≤ 1/(4*(D : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).2
    calc
      _ = (8*(D : ℝ)*(derivativeCap q H : ℝ))/(S : ℝ) := by ring
      _ ≤ 1 := (div_le_one hS).2 hcomp
  have ht := hd.trans ((mul_le_mul_of_nonneg_left hdist hcap.le).trans hbudget)
  have hp := norm_sub_norm_le (V w) (LFunctionTrivChar₁ q w)
  have hf := norm_sub_norm_le (LFunctionTrivChar₁ q w) (LFunctionTrivChar₁ q z)
  rw [norm_sub_rev] at hf
  have hadd : (1 : ℝ)/D = 1/(4*(D : ℝ))+1/(4*(D : ℝ))+1/(2*(D : ℝ)) := by ring
  rw [hadd] at hcert
  linarith only [hcert,he,hp,hf,ht]

/-- Each checked finite vertex margin transfers to the actual
regularized principal function everywhere on the box. -/
theorem principal_box_margin (q L H D : ℕ) [NeZero q] (hL : 0 < L) (hD : 0 < D)
    (hc : GridCertified q L H D) {z : ℂ} (hz : InBox L H z) :
    1/(2*(D : ℝ)) ≤ ‖LFunctionTrivChar₁ q z‖ :=
  principal_box_margin_of_vertices q L H D hL hD (principalPartial q (truncation q H D))
    (fun _ hw => principal_partial_box_error q L H D hD hw) hc hz

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightBoxGrid
