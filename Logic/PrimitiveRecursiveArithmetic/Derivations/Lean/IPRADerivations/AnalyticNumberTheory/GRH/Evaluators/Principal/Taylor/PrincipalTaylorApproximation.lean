import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalApproximantBounds

/-!
# Taylor polynomial from a finite principal approximant

The finite corrected Dirichlet sum uses explicit truncation to pay a
quarter of the requested error on the original outer disk. Taylor
truncation and a common Gaussian-rational coefficient denominator pay
the remaining error on the original inner disk.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorApproximation

open Complex DirichletCharacter Metric Set Polynomial
open FiniteCauchyApproximation
open GaussianTaylorGrid (snap shifted_error)
open QuarticTaylorApproximation (anchor innerRadius outerRadius magnitude terms denominator
  anchor_ge radius_facts relative_gap grid_payment)
open PrincipalApproximantBounds (principalPartial principalPartial_error_le
  differentiable_principalPartial norm_principal_positive_half_plane)

/-- Truncation length for a quarter of the requested error on the outer disk. -/
def outerTruncationBase (q J k : ℕ) : ℕ :=
  512*q*(2*anchor J+1)*(2*anchor J)*2^k

def outerTruncation (q J k : ℕ) : ℕ := (outerTruncationBase q J k)^128

private theorem outer_geometry (J : ℕ) {z : ℂ}
    (hz : z ∈ closedBall (anchor J : ℂ) (outerRadius J)) :
    1/128 ≤ z.re ∧ ‖z‖ ≤ 2*(anchor J : ℝ) := by
  let a : ℝ := anchor J
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hdist : ‖z-(a : ℂ)‖ ≤ a-1/128 := by
    simpa only [outerRadius,mem_closedBall,dist_eq_norm,a,Complex.ofReal_natCast] using hz
  have hre := (Complex.abs_re_le_norm (z-(a : ℂ))).trans hdist
  rw [Complex.sub_re,Complex.ofReal_re] at hre
  refine ⟨by linarith only [(abs_le.1 hre).1],(norm_le_norm_sub_add z (a : ℂ)).trans ?_⟩
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  linarith only [hdist]

theorem partial_outer_error (q J k : ℕ) [NeZero q] {z : ℂ}
    (hz : z ∈ closedBall (anchor J : ℂ) (outerRadius J)) :
    ‖principalPartial q (outerTruncation q J k) z-LFunctionTrivChar₁ q z‖ ≤
      (1/2 : ℝ)^k/4 := by
  let A : ℝ := outerTruncationBase q J k
  let N := outerTruncation q J k
  let B : ℝ := 2*(anchor J : ℝ)
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.2 hq
  have hB : 0 < B := by dsimp only [B]; linarith [anchor_ge J]
  have hA : 0 < A := by unfold A outerTruncationBase anchor; positivity
  have hN : 0 < N := by unfold N outerTruncation outerTruncationBase anchor; positivity
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨hσ,hzB⟩ := outer_geometry J hz
  have hz₀ : 0 < z.re := (by norm_num : (0 : ℝ) < 1/128).trans_le hσ
  have hsub : ‖z-1‖ ≤ B+1 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith only [hzB])
  have hroot : (N : ℝ)^(-(1/128) : ℝ) = A⁻¹ := by
    have hd : (N : ℝ) = A^128 := by unfold N A outerTruncation; push_cast; rfl
    rw [hd,← Real.rpow_natCast,← Real.rpow_mul hA.le]
    norm_num [Real.rpow_neg_one]
  have hp : (N : ℝ)^(-z.re)/z.re ≤ A⁻¹/(1/128) := by
    refine (div_le_div_of_nonneg_right ?_ hz₀.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hσ)
    rw [← hroot]
    exact Real.rpow_le_rpow_of_exponent_le hN' (by linarith only [hσ])
  have hcoef : ‖z-1‖*‖z‖ ≤ (B+1)*B := mul_le_mul hsub hzB (norm_nonneg _) (by positivity)
  refine (principalPartial_error_le q N hN hz₀).trans ?_
  calc
    _ ≤ (q : ℝ)*((B+1)*B*(A⁻¹/(1/128))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hcoef hp (by positivity) (by positivity)) hq'.le
    _ = _ := by
      have he : A = 512*(q : ℝ)*(B+1)*B*2^k := by unfold A outerTruncationBase B; push_cast; ring
      rw [he]
      simp only [one_div,inv_pow]
      field_simp [hq'.ne',hB.ne',show B+1 ≠ 0 by positivity]
      ring

theorem norm_partial_outer_disk (q J k : ℕ) [NeZero q] {z : ℂ}
    (hz : z ∈ closedBall (anchor J : ℂ) (outerRadius J)) :
    ‖principalPartial q (outerTruncation q J k) z‖ ≤ (magnitude q J : ℝ) := by
  let a : ℝ := anchor J
  have ha : 0 ≤ a := Nat.cast_nonneg _
  obtain ⟨hσ,hzB⟩ := outer_geometry J hz
  have hF := norm_principal_positive_half_plane q (by norm_num : (0 : ℝ) < 1/128) hσ hzB
  have hscalar : 2*a+3+(2*a+1)*(2*a)/(1/128) ≤ 2048*(a+1)^2 := by
    norm_num
    nlinarith only [ha,sq_nonneg a]
  have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  have hF' := hF.trans (mul_le_mul_of_nonneg_left hscalar hq)
  have he := (partial_outer_error q J k hz).trans
    (div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num))
  have hb : (1 : ℝ)/4 ≤ 2048*(a+1)^2 := by nlinarith only [ha,sq_nonneg a]
  have htriangle := norm_le_norm_sub_add (principalPartial q (outerTruncation q J k) z)
    (LFunctionTrivChar₁ q z)
  change _ ≤ (↑(2048*(q+1)*(anchor J+1)^2 : ℕ) : ℝ)
  push_cast
  change _ ≤ 2048*((q : ℝ)+1)*(a+1)^2
  nlinarith only [htriangle,hF',he,hb]

/-- Rounded coefficients come from the literal finite corrected sum. -/
noncomputable def approximant (q J k : ℕ) : Polynomial ℂ :=
  shifted (snap (denominator q J (k+1)) ∘ coefficient
    (principalPartial q (outerTruncation q J k)) (anchor J : ℂ) (outerRadius J))
    (anchor J : ℂ) (terms q J (k+1))

theorem approximant_degree_le (q J k : ℕ) :
    (approximant q J k).natDegree ≤ terms q J (k+1) := shifted_degree_le _ _ _

theorem approximant_error (q J k : ℕ) [NeZero q] {z : ℂ}
    (hz : ‖z-(anchor J : ℂ)‖ ≤ innerRadius J) :
    ‖(approximant q J k).eval z-LFunctionTrivChar₁ q z‖ ≤ (1/2 : ℝ)^k := by
  let n := terms q J (k+1)
  let F := principalPartial q (outerTruncation q J k)
  let co := coefficient F (anchor J : ℂ) (outerRadius J)
  let P := shifted co (anchor J : ℂ) n
  let Q := approximant q J k
  have hr := radius_facts J
  have hM : ∀ x ∈ sphere (anchor J : ℂ) (outerRadius J), ‖F x‖ ≤ (magnitude q J : ℝ) :=
    fun x hx => norm_partial_outer_disk q J k (mem_closedBall.2 (mem_sphere.1 hx).le)
  have htail := shifted_cauchy_error F (anchor J : ℂ) hr.1 hr.2.1
    (differentiable_principalPartial q (outerTruncation q J k)).differentiableOn hM n hz
  have hbudget := CauchyDegreeBudget.tail_le_half_precision (magnitude q J) (128*anchor J) (k+1)
    (by unfold anchor; positivity) (div_nonneg hr.1 (hr.1.trans_lt hr.2.1).le) (relative_gap J)
  have hP : ‖P.eval z-F z‖ ≤ (1/2 : ℝ)^(k+1)/2 := by
    rw [norm_sub_rev]; exact htail.trans hbudget
  have hgrid := shifted_error co (anchor J : ℂ) z n (denominator q J (k+1))
    (by unfold denominator; positivity) (show 1 ≤ (anchor J : ℝ)+1 by linarith only [anchor_ge J])
    (hz.trans (by unfold innerRadius; linarith only))
  have hQ : ‖Q.eval z-P.eval z‖ ≤ (1/2 : ℝ)^(k+1)/2 := hgrid.trans (grid_payment q J (k+1))
  have hz' : z ∈ closedBall (anchor J : ℂ) (outerRadius J) :=
    mem_closedBall.2 ((dist_eq_norm _ _).trans_le (hz.trans hr.2.1.le))
  have hF := partial_outer_error q J k hz'
  have h₁ := norm_sub_le_norm_sub_add_norm_sub (P.eval z) (F z) (LFunctionTrivChar₁ q z)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (Q.eval z) (P.eval z) (LFunctionTrivChar₁ q z)
  change ‖Q.eval z-LFunctionTrivChar₁ q z‖ ≤ _
  rw [pow_succ] at hP hQ
  linarith only [hP,hQ,hF,h₁,h₂,show 0 ≤ (1/2 : ℝ)^k by positivity]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorApproximation
