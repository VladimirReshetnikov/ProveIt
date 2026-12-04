import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.CauchyDegreeBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.GaussianTaylorGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.QuarticApproximantDiskBounds

/-!
# Explicit finite Taylor approximation of the actual quartic L-function

Use the report's anchor and two radii. A single Gaussian-rational shifted
polynomial pays the specified value error throughout the rectangle and all
the original left-contour disks.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorApproximation

open FiniteCauchyApproximation GaussianTaylorGrid
open QuarticCharacterReading (character)
open ComplexQuarticTableReading (character_ne_principal)
open Metric Polynomial Set

/-- Integer anchor used in the one-sided endpoint. -/
def anchor (J : ℕ) : ℕ := 1024*(J+12)^2

noncomputable def innerRadius (J : ℕ) : ℝ := anchor J-1/64
noncomputable def outerRadius (J : ℕ) : ℝ := anchor J-1/128

/-- The original outer-disk magnitude budget, with conductor q. -/
def magnitude (q J : ℕ) : ℕ := 2048*(q+1)*(anchor J+1)^2

/-- Geometric-tail degree cap for the requested value accuracy. -/
def terms (q J k : ℕ) : ℕ := CauchyDegreeBudget.terms (magnitude q J) (128*anchor J) k

/-- One denominator for all rounded shifted coefficients. -/
def denominator (q J k : ℕ) : ℕ :=
  4*2^k*(terms q J k+1)*(anchor J+1)^(terms q J k)

/-- Taylor polynomial after Gaussian-rational rounding in the shifted basis. -/
noncomputable def approximant (m : ℕ) (hm : Nat.Prime (4*m+1)) (J k : ℕ) : Polynomial ℂ :=
  let q := 4*m+1
  shifted (snap (denominator q J k) ∘ coefficient (character m hm).LFunction
    (anchor J : ℂ) (outerRadius J)) (anchor J : ℂ) (terms q J k)

theorem approximant_degree_le (m J k : ℕ) (hm : Nat.Prime (4*m+1)) :
    (approximant m hm J k).natDegree ≤ terms (4*m+1) J k :=
  shifted_degree_le _ _ _

theorem anchor_ge (J : ℕ) : (1024 : ℝ) ≤ (anchor J : ℝ) := by
  unfold anchor
  push_cast
  nlinarith [sq_nonneg (J : ℝ), Nat.cast_nonneg (α := ℝ) J]

theorem radius_facts (J : ℕ) :
    0 ≤ innerRadius J ∧ innerRadius J < outerRadius J ∧ outerRadius J < (anchor J : ℝ) := by
  have ha := anchor_ge J
  unfold innerRadius outerRadius
  constructor
  · linarith only [ha]
  exact ⟨by linarith only, by linarith only⟩

theorem relative_gap (J : ℕ) :
    1/((128*anchor J : ℕ) : ℝ) ≤ 1-innerRadius J/outerRadius J := by
  have ha : 0 < (anchor J : ℝ) := (by norm_num : (0 : ℝ) < 1024).trans_le (anchor_ge J)
  have hR : 0 < outerRadius J := (radius_facts J).1.trans_lt (radius_facts J).2.1
  have hcomp := (div_le_div_iff_of_pos_left (by norm_num : (0 : ℝ) < 1/128) ha hR).2
    (radius_facts J).2.2.le
  calc
    _ = (1/128 : ℝ)/(anchor J : ℝ) := by push_cast; ring
    _ ≤ (1/128 : ℝ)/outerRadius J := hcomp
    _ = _ := by
      have hdiff : outerRadius J-innerRadius J = 1/128 := by
        unfold innerRadius outerRadius
        ring
      rw [← hdiff, sub_div,div_self hR.ne']

theorem norm_on_outer_disk {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (J : ℕ)
    {z : ℂ} (hz : z ∈ closedBall (anchor J : ℂ) (outerRadius J)) :
    ‖χ.LFunction z‖ ≤ (magnitude q J : ℝ) := by
  let a : ℝ := anchor J
  have ha : 0 ≤ a := by positivity
  have hq : 0 ≤ (q : ℝ) := by positivity
  have hdist : ‖z-(a : ℂ)‖ ≤ a-1/128 := by
    simpa [outerRadius,a,dist_eq_norm] using hz
  have hre := (Complex.abs_re_le_norm (z-(a : ℂ))).trans hdist
  rw [Complex.sub_re,Complex.ofReal_re] at hre
  have hzre : 1/128 ≤ z.re := by linarith only [(abs_le.1 hre).1]
  have hzn : ‖z‖ ≤ 2*a := by
    refine (norm_le_norm_sub_add z (a : ℂ)).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
    linarith only [hdist]
  have hbound := NonprincipalApproximantDiskBounds.norm_on_positive_half_plane χ hχ
    (by norm_num : (0 : ℝ) < 1/128) hzre hzn
  refine hbound.trans ?_
  change _ ≤ (↑(2048*(q+1)*(anchor J+1)^2 : ℕ) : ℝ)
  push_cast
  change _ ≤ 2048*(q+1)*(a+1)^2
  have hscalar : 1+2*a/(1/128) ≤ 2048*(a+1)^2 := by
    norm_num [div_eq_mul_inv]
    nlinarith only [ha,sq_nonneg a]
  calc
    _ ≤ q*(2048*(a+1)^2) := mul_le_mul_of_nonneg_left hscalar hq
    _ ≤ (q+1)*(2048*(a+1)^2) := mul_le_mul_of_nonneg_right (by linarith only) (by positivity)
    _ = _ := by ring

theorem nonprincipal_cauchy_coefficient_norm_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (J j : ℕ) :
    ‖coefficient χ.LFunction (anchor J : ℂ) (outerRadius J) j‖ ≤
      (magnitude q J : ℝ) := by
  have hR : 1 ≤ outerRadius J := by
    unfold outerRadius
    linarith only [anchor_ge J]
  have hM : ∀ z ∈ sphere (anchor J : ℂ) (outerRadius J),
      ‖χ.LFunction z‖ ≤ (magnitude q J : ℝ) :=
    fun z hz => norm_on_outer_disk χ hχ J (mem_closedBall.2 (mem_sphere.1 hz).le)
  refine (norm_coefficient_le _ _ (zero_lt_one.trans_le hR) hM j).trans ?_
  exact mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by positivity) ((inv_le_one₀ (zero_lt_one.trans_le hR)).2 hR))

/-- The original quartic bound is the nonprincipal coefficient bound
at the quartic character. -/
theorem cauchy_coefficient_norm_le (m J : ℕ) (hm : Nat.Prime (4*m+1)) (j : ℕ) :
    ‖coefficient (character m hm).LFunction (anchor J : ℂ) (outerRadius J) j‖ ≤
      (magnitude (4*m+1) J : ℝ) := by
  letI : NeZero (4*m+1) := ⟨hm.ne_zero⟩
  exact nonprincipal_cauchy_coefficient_norm_le (character m hm) (character_ne_principal m hm) J j

/-- The report's rectangle leaves radius 1/256 for a Cauchy derivative estimate. -/
theorem mem_inner_disk_margin_of_rectangle (J : ℕ) {z : ℂ}
    (hleft : 1/32 ≤ z.re) (hright : z.re ≤ 4) (hheight : |z.im| ≤ (J : ℝ)+8) :
    ‖z-(anchor J : ℂ)‖ ≤ innerRadius J-1/256 := by
  let a : ℝ := anchor J
  have ha : 1024 ≤ a := anchor_ge J
  have hrel : |z.re-a| ≤ a-1/32 := abs_le.2 ⟨by linarith only [hleft], by linarith only [hright,ha]⟩
  have h₁ : (z.re-a)^2 ≤ (a-1/32)^2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hrel 2
  have h₂ : z.im^2 ≤ ((J : ℝ)+8)^2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hheight 2
  have hgeom : (a-1/32)^2+((J : ℝ)+8)^2 ≤ (a-1/64-1/256)^2 := by
    have heq : a = 1024*((J : ℝ)+12)^2 := by simp [a,anchor]
    nlinarith only [heq, Nat.cast_nonneg (α := ℝ) J, sq_nonneg (J : ℝ)]
  change ‖z-(a : ℂ)‖ ≤ a-1/64-1/256
  have hnorm : ‖z-(a : ℂ)‖^2 = (z.re-a)^2+z.im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im,sub_zero]
    ring
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by linarith only [ha])
  rw [hnorm]
  exact (add_le_add h₁ h₂).trans hgeom

/-- The exact rectangle of the one-sided endpoint lies in the inner disk. -/
theorem mem_inner_disk_of_rectangle (J : ℕ) {z : ℂ}
    (hleft : 1/32 ≤ z.re) (hright : z.re ≤ 4) (hheight : |z.im| ≤ (J : ℝ)+8) :
    ‖z-(anchor J : ℂ)‖ ≤ innerRadius J :=
  (mem_inner_disk_margin_of_rectangle J hleft hright hheight).trans
    (sub_le_self _ (by norm_num))

theorem grid_payment (q J k : ℕ) :
    (terms q J k : ℝ)*(2/(denominator q J k : ℝ))*((anchor J : ℝ)+1)^(terms q J k) ≤
      (1/2 : ℝ)^k/2 := by
  unfold denominator
  push_cast
  rw [one_div,inv_pow]
  let n := terms q J k
  let B : ℝ := (anchor J : ℝ)+1
  have hB : 0 < B := by positivity
  change (n : ℝ)*(2/(4*2^k*((n : ℝ)+1)*B^n))*B^n ≤ ((2 : ℝ)^k)⁻¹/2
  have h₂ : (0 : ℝ) < 2^k := by positivity
  have hn : (0 : ℝ) < (n : ℝ)+1 := by positivity
  have hb : 0 < B^n := by positivity
  have heq : (n : ℝ)*(2/(4*2^k*((n : ℝ)+1)*B^n))*B^n =
      ((n : ℝ)/((n : ℝ)+1))*(((2 : ℝ)^k)⁻¹/2) := by
    field_simp
    ring
  rw [heq]
  exact mul_le_of_le_one_left (by positivity) ((div_le_one hn).2 (by linarith only))

/-- Uniform truncation error before rounding or evaluating the coefficients. -/
theorem nonprincipal_unrounded_approximant_error {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (J k : ℕ) {z : ℂ}
    (hz : ‖z-(anchor J : ℂ)‖ ≤ innerRadius J) :
    ‖χ.LFunction z-
      (shifted (coefficient χ.LFunction (anchor J : ℂ) (outerRadius J))
        (anchor J : ℂ) (terms q J k)).eval z‖ ≤ (1/2 : ℝ)^k/2 := by
  let n := terms q J k
  let L := χ.LFunction
  have hd : DifferentiableOn ℂ L (closedBall (anchor J : ℂ) (outerRadius J)) :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
  have hM : ∀ x ∈ sphere (anchor J : ℂ) (outerRadius J), ‖L x‖ ≤ (magnitude q J : ℝ) :=
    fun x hx => norm_on_outer_disk χ hχ J (mem_closedBall.2 (mem_sphere.1 hx).le)
  have hr := radius_facts J
  have htail := shifted_cauchy_error L (anchor J : ℂ) hr.1 hr.2.1 hd hM n hz
  have hbudget := CauchyDegreeBudget.tail_le_half_precision (magnitude q J) (128*anchor J) k
    (by unfold anchor; positivity) (div_nonneg hr.1 (hr.1.trans_lt hr.2.1).le) (relative_gap J)
  exact htail.trans hbudget

/-- The original quartic truncation estimate. -/
theorem unrounded_approximant_error (m J k : ℕ) (hm : Nat.Prime (4*m+1)) {z : ℂ}
    (hz : ‖z-(anchor J : ℂ)‖ ≤ innerRadius J) :
    ‖(character m hm).LFunction z-
      (shifted (coefficient (character m hm).LFunction (anchor J : ℂ) (outerRadius J))
        (anchor J : ℂ) (terms (4*m+1) J k)).eval z‖ ≤ (1/2 : ℝ)^k/2 := by
  letI : NeZero (4*m+1) := ⟨hm.ne_zero⟩
  exact nonprincipal_unrounded_approximant_error (character m hm) (character_ne_principal m hm) J k hz

/-- Uniform value approximation on the entire inner disk at precision (2^{-k}). -/
theorem approximant_error (m J k : ℕ) (hm : Nat.Prime (4*m+1)) {z : ℂ}
    (hz : ‖z-(anchor J : ℂ)‖ ≤ innerRadius J) :
    ‖(approximant m hm J k).eval z-(character m hm).LFunction z‖ ≤ (1/2 : ℝ)^k := by
  let q := 4*m+1
  let n := terms q J k
  let L := (character m hm).LFunction
  let co := coefficient L (anchor J : ℂ) (outerRadius J)
  let P := shifted co (anchor J : ℂ) n
  let Q := approximant m hm J k
  have hP : ‖P.eval z-L z‖ ≤ (1/2 : ℝ)^k/2 := by
    rw [norm_sub_rev]
    exact unrounded_approximant_error m J k hm hz
  have hgrid := GaussianTaylorGrid.shifted_error co (anchor J : ℂ) z n (denominator q J k)
    (by unfold denominator; positivity) (show 1 ≤ (anchor J : ℝ)+1 by linarith only [anchor_ge J])
    (hz.trans (by unfold innerRadius; linarith only))
  have hQ : ‖Q.eval z-P.eval z‖ ≤ (1/2 : ℝ)^k/2 := hgrid.trans (grid_payment q J k)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hQ hP).trans_eq (add_halves _))

/-- Each left-contour disk is included in the inner Taylor disk. -/
theorem left_disk_mem_inner_disk (J : ℕ) {c z : ℂ}
    (hc : c.re = 2) (hc' : |c.im| ≤ (J : ℝ)+1/2) (hz : z ∈ closedBall c (63/32)) :
    ‖z-(anchor J : ℂ)‖ ≤ innerRadius J := by
  have hdist : ‖z-c‖ ≤ (63/32 : ℝ) := by simpa [mem_closedBall,dist_eq_norm] using hz
  have hre := (Complex.abs_re_le_norm (z-c)).trans hdist
  have him := (Complex.abs_im_le_norm (z-c)).trans hdist
  rw [Complex.sub_re,hc] at hre
  rw [Complex.sub_im] at him
  have hleft : 1/32 ≤ z.re := by linarith only [(abs_le.1 hre).1]
  have hright : z.re ≤ 4 := by linarith only [(abs_le.1 hre).2]
  have hheight : |z.im| ≤ (J : ℝ)+8 := by
    have h := abs_sub_abs_le_abs_sub z.im c.im
    exact (sub_le_iff_le_add.1 h).trans (by linarith only [hc',him])
  exact mem_inner_disk_of_rectangle J hleft hright hheight

/-- Each original disk uses the same polynomial and degree budget. -/
theorem left_disk_approximation (m J k : ℕ) (hm : Nat.Prime (4*m+1)) {c z : ℂ}
    (hc : c.re = 2) (hc' : |c.im| ≤ (J : ℝ)+1/2) (hz : z ∈ closedBall c (63/32)) :
    ‖(approximant m hm J k).eval z-(character m hm).LFunction z‖ ≤ (1/2 : ℝ)^k :=
  approximant_error m J k hm (left_disk_mem_inner_disk J hc hc' hz)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorApproximation
