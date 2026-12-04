import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.QuarticSplitDerivatives
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticBoxCover

/-!
# Quantitative logarithmic derivative comparison

A lower margin for a nonprincipal Dirichlet function and a value error below
half that margin control the logarithmic derivative of the same split
polynomial throughout the right-hand box.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticSplitLogDerivative

open Metric Polynomial QuarticTaylorApproximation QuarticSplitDerivatives QuarticTaylorSplit
open GaussianTaylorGrid OneSidedSplitPolynomial
open QuarticCharacterReading (character)
open ComplexQuarticTableReading (character_ne_principal)

/-- Compare the logarithmic quotients when both denominators have uniform margins. -/
theorem norm_quotient_difference_le (p p' f f' : ℂ) {μ ε ε' B : ℝ}
    (hμ : 0 < μ) (hp : μ/2 ≤ ‖p‖) (hf : μ ≤ ‖f‖)
    (hval : ‖p-f‖ ≤ ε) (hder : ‖p'-f'‖ ≤ ε') (hB : ‖f'‖ ≤ B) :
    ‖p'/p-f'/f‖ ≤ 2*ε'/μ+2*B*ε/μ^2 := by
  have hp₀ : 0 < ‖p‖ := (show 0 < μ/2 by positivity).trans_le hp
  have hf₀ : 0 < ‖f‖ := hμ.trans_le hf
  have heq : p'/p-f'/f = (p'-f')/p+f'*(f-p)/(p*f) := by
    field_simp [norm_pos_iff.1 hp₀,norm_pos_iff.1 hf₀]
    ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div,norm_div,norm_mul,norm_mul,norm_sub_rev f p]
  calc
    _ ≤ ε'/(μ/2)+(B*ε)/((μ/2)*μ) := by
      apply add_le_add
      · exact (div_le_div_of_nonneg_right hder hp₀.le).trans
          (div_le_div_of_nonneg_left ((norm_nonneg _).trans hder) (by positivity) hp)
      · have hε := (norm_nonneg _).trans hval
        have hBn := (norm_nonneg _).trans hB
        have hden : μ/2*μ ≤ ‖p‖*‖f‖ := mul_le_mul hp hf hμ.le (norm_nonneg _)
        exact (div_le_div_of_nonneg_right (mul_le_mul hB hval (norm_nonneg _) hBn) (by positivity)).trans
          (div_le_div_of_nonneg_left (mul_nonneg hBn hε) (by positivity) hden)
    _ = _ := by field_simp [hμ.ne']

/-- A derivative cap on the full original rectangle. -/
def derivativeCap (q J : ℕ) : ℕ := 256*q*(1+128*(J+14))

theorem norm_nonprincipal_derivative_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (J : ℕ) {z : ℂ}
    (hleft : 1/32 ≤ z.re) (hright : z.re ≤ 4) (hheight : |z.im| ≤ (J : ℝ)+8) :
    ‖deriv χ.LFunction z‖ ≤ (derivativeCap q J : ℝ) := by
  let L := χ.LFunction
  have hL : Differentiable ℂ L := DirichletCharacter.differentiable_LFunction hχ
  have hb : ∀ w ∈ sphere z (1/256), ‖L w‖ ≤ q*(1+128*((J : ℝ)+14)) := by
    intro w hw
    have hdist : ‖w-z‖ = 1/256 := by simpa only [mem_sphere,dist_eq_norm] using hw
    have hre := (Complex.abs_re_le_norm (w-z)).trans_eq hdist
    rw [Complex.sub_re] at hre
    have hwre : 1/128 ≤ w.re := by linarith only [hleft,(abs_le.1 hre).1]
    have hzn : ‖z‖ ≤ (J : ℝ)+12 := by
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      rw [abs_of_nonneg (by linarith only [hleft])]
      linarith only [hheight,hright]
    have hwn : ‖w‖ ≤ (J : ℝ)+14 := by
      refine (norm_le_norm_sub_add w z).trans ?_
      rw [hdist]
      linarith only [hzn]
    have hh := NonprincipalApproximantDiskBounds.norm_on_positive_half_plane χ hχ
      (by norm_num : (0 : ℝ) < 1/128) hwre hwn
    exact hh.trans_eq (by ring)
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0 : ℝ) < 1/256) hL.diffContOnCl hb
  refine hc.trans_eq ?_
  unfold derivativeCap
  push_cast
  ring

theorem norm_derivative_le (m J : ℕ) (hm : Nat.Prime (4*m+1)) {z : ℂ}
    (hleft : 1/32 ≤ z.re) (hright : z.re ≤ 4) (hheight : |z.im| ≤ (J : ℝ)+8) :
    ‖deriv (character m hm).LFunction z‖ ≤ (derivativeCap (4*m+1) J : ℝ) :=
  norm_nonprincipal_derivative_le (character m hm) (character_ne_principal m hm)
    J hleft hright hheight

/-- A single value-error bound controls the logarithmic derivative on
the contour wherever the nonprincipal Dirichlet function has a positive margin. -/
theorem log_derivative_error_of_nonprincipal_disk_approximation {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (J : ℕ) (P : Polynomial ℂ) {μ ε : ℝ}
    (hμ : 0 < μ) (hsmall : ε ≤ μ/2)
    (happrox : ∀ z, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J →
      ‖P.eval z-χ.LFunction z‖ ≤ ε)
    {z : ℂ} (hleft : 1/32 ≤ z.re) (hright : z.re ≤ 4)
    (hheight : |z.im| ≤ (J : ℝ)+8)
    (hlo : μ ≤ ‖χ.LFunction z‖) :
    μ/2 ≤ ‖P.eval z‖ ∧
      ‖P.derivative.eval z/P.eval z-deriv χ.LFunction z/
        χ.LFunction z‖ ≤
      512*ε/μ+2*(derivativeCap q J : ℝ)*ε/μ^2 := by
  have hv := happrox z (mem_inner_disk_of_rectangle J hleft hright hheight)
  have hd := derivative_error_of_entire_disk_approximation J
    (DirichletCharacter.differentiable_LFunction hχ) P happrox hleft hright hheight
  have hB := norm_nonprincipal_derivative_le χ hχ J hleft hright hheight
  have hnorm := norm_sub_norm_le (χ.LFunction z) (P.eval z)
  rw [norm_sub_rev] at hnorm
  have hp : μ/2 ≤ ‖P.eval z‖ := by linarith only [hnorm,hlo,hv,hsmall]
  refine ⟨hp, (norm_quotient_difference_le _ _ _ _ hμ hp hlo hv hd hB).trans_eq ?_⟩
  ring

/-- A single value-error bound controls the logarithmic derivative on
the contour wherever the actual quartic function has a positive margin. -/
theorem log_derivative_error_of_disk_approximation (m J : ℕ)
    (hm : Nat.Prime (4*m+1)) (P : Polynomial ℂ) {μ ε : ℝ}
    (hμ : 0 < μ) (hsmall : ε ≤ μ/2)
    (happrox : ∀ z, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J →
      ‖P.eval z-(character m hm).LFunction z‖ ≤ ε)
    {z : ℂ} (hleft : 1/32 ≤ z.re) (hright : z.re ≤ 4)
    (hheight : |z.im| ≤ (J : ℝ)+8)
    (hlo : μ ≤ ‖(character m hm).LFunction z‖) :
    μ/2 ≤ ‖P.eval z‖ ∧
      ‖P.derivative.eval z/P.eval z-deriv (character m hm).LFunction z/
        (character m hm).LFunction z‖ ≤
      512*ε/μ+2*(derivativeCap (4*m+1) J : ℝ)*ε/μ^2 :=
  log_derivative_error_of_nonprincipal_disk_approximation (character m hm)
    (character_ne_principal m hm) J P hμ hsmall happrox hleft hright hheight hlo

/-- The actual finite grid certificate supplies the right-hand margin.
The same split polynomial has no roots in that box and admits an explicit
logarithmic derivative comparison there. -/
theorem log_derivative_error_of_certified_box (m J L H D : ℕ)
    (hm : Nat.Prime (4*m+1)) (hL : 0 < L) (hD : 0 < D) (hHJ : H ≤ J+8)
    {stages radii} (hc : ComplexQuarticBoxCover.GridCertified m L H D stages radii)
    (P : Polynomial ℂ) {ε : ℝ} (hε : ε ≤ 1/(4*(D : ℝ)))
    (happrox : ∀ z, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J →
      ‖P.eval z-(character m hm).LFunction z‖ ≤ ε)
    {z : ℂ} (hz : ComplexQuarticBoxCover.InBox L H z) :
    1/(4*(D : ℝ)) ≤ ‖P.eval z‖ ∧
      ‖P.derivative.eval z/P.eval z-deriv (character m hm).LFunction z/
        (character m hm).LFunction z‖ ≤
      (1024*(D : ℝ)+8*(D : ℝ)^2*(derivativeCap (4*m+1) J : ℝ))*ε := by
  have hD₀ : 0 < (D : ℝ) := by exact_mod_cast hD
  have hμ : 0 < (1 : ℝ)/(2*(D : ℝ)) := by positivity
  have hhalf : (1 : ℝ)/(2*(D : ℝ))/2 = 1/(4*(D : ℝ)) := by ring
  have hleft : 1/32 ≤ z.re := by
    have h₀ : (0 : ℝ) ≤ 1/(16*(L : ℝ)) := by positivity
    have h₁ := hz.1
    unfold ComplexQuarticBoxCover.left at h₁
    linarith only [h₀,h₁]
  have hheight : |z.im| ≤ (J : ℝ)+8 :=
    hz.2.2.trans (by exact_mod_cast hHJ)
  have hlo := (ComplexQuarticBoxCover.LFunction_box_margin m L H D hm hL hD hc hz).1
  obtain ⟨hP,hcomp⟩ := log_derivative_error_of_disk_approximation m J hm P hμ
    (by rwa [hhalf]) happrox hleft hz.2.1 hheight hlo
  rw [hhalf] at hP
  refine ⟨hP,hcomp.trans_eq ?_⟩
  field_simp [hD₀.ne']
  ring

/-- Lipschitz coefficient for the split logarithmic derivative on the certified box. -/
def comparisonCost (q J D : ℕ) : ℕ := 1024*D+8*D^2*derivativeCap q J

/-- Working precision that pays the right-side comparison and the left-side
value margin at once. -/
def comparisonPrecision (q J D k : ℕ) : ℕ :=
  k+3+(Nat.log 2 (4*D+comparisonCost q J D)).succ

theorem comparison_payment (q J D k : ℕ) (hD : 0 < D) :
    let e := comparisonPrecision q J D k
    (1/2 : ℝ)^e ≤ 1/(4*(D : ℝ)) ∧
    (comparisonCost q J D : ℝ)*(1/2 : ℝ)^e ≤ (1/2 : ℝ)^k := by
  let e := comparisonPrecision q J D k
  let l := (Nat.log 2 (4*D+comparisonCost q J D)).succ
  let A := 4*D+comparisonCost q J D
  have hA : (A : ℝ) ≤ (2 : ℝ)^l := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) A).le
  have hpow : (1/2 : ℝ)^e ≤ (1/2 : ℝ)^k/(2 : ℝ)^l := by
    change (1/2 : ℝ)^(k+3+l) ≤ _
    rw [pow_add, show (1/2 : ℝ)^l = ((2 : ℝ)^l)⁻¹ by simp only [one_div,inv_pow],
      ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  have ha : (0 : ℝ) ≤ (comparisonCost q J D : ℝ) := by positivity
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hDle : 4*(D : ℝ) ≤ (A : ℝ) := by
    have h : 4*D ≤ A := Nat.le_add_right _ _
    exact_mod_cast h
  have hCost : (comparisonCost q J D : ℝ) ≤ (A : ℝ) := by
    have h : comparisonCost q J D ≤ A := Nat.le_add_left _ _
    exact_mod_cast h
  refine ⟨hpow.trans ?_, (mul_le_mul_of_nonneg_left hpow ha).trans ?_⟩
  · exact (div_le_div_of_nonneg_right
      (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity) (hDle.trans hA))
  · rw [← mul_div_assoc]
    refine (div_le_iff₀ (by positivity : (0 : ℝ) < 2^l)).2 ?_
    exact (mul_le_mul_of_nonneg_right (hCost.trans hA) (by positivity)).trans_eq
      (_root_.mul_comm _ _)

/-- A bounded split Gaussian-rational polynomial simultaneously supplies
the original left-side value error and right-side comparison at precision
(2^{-k}), whenever the actual finite grid certificate passes. -/
theorem exists_split_for_certified_box (m J L H D k : ℕ)
    (hm : Nat.Prime (4*m+1)) (hL : 0 < L) (hD : 0 < D) (hHJ : H ≤ J+8)
    {stages radii} (hc : ComplexQuarticBoxCover.GridCertified m L H D stages radii) :
    let q := 4*m+1
    let e := comparisonPrecision q J D k
    let D₀ := coefficientDenominator q J e
    let E := splitDenominator q J e
    let R := D₀*magnitude q J+3
    ∃ n : ℕ, ∃ u v : Fin n → ℤ, ∃ u₀ v₀ : ℤ, n ≤ rootCountBound q J e ∧
      (∀ i, |u i| ≤ (E*R : ℕ) ∧ |v i| ≤ (E*R : ℕ)) ∧
      |u₀| ≤ (D₀*magnitude q J : ℕ) ∧ |v₀| ≤ (D₀*magnitude q J : ℕ) ∧
      let P := splitPolynomial Finset.univ (fun i => (anchor J : ℂ)+point E (u i) (v i))
        (point D₀ u₀ v₀)
      (∀ z, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J →
        ‖P.eval z-(character m hm).LFunction z‖ ≤ 1/8) ∧
      ∀ z, ComplexQuarticBoxCover.InBox L H z →
        1/(4*(D : ℝ)) ≤ ‖P.eval z‖ ∧
          ‖P.derivative.eval z/P.eval z-deriv (character m hm).LFunction z/
            (character m hm).LFunction z‖ ≤ (1/2 : ℝ)^k := by
  let q := 4*m+1
  let e := comparisonPrecision q J D k
  have h₃ : 3 ≤ e := by unfold e comparisonPrecision; omega
  obtain ⟨n,u,v,u₀,v₀,hn,hroots,hleadRe,hleadIm,herr⟩ :=
    exists_split_approximation m J e hm (by omega)
  refine ⟨n,u,v,u₀,v₀,hn,hroots,hleadRe,hleadIm,?_,?_⟩
  · intro z hz
    exact (herr z hz).trans ((pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num) h₃).trans_eq (by norm_num))
  · intro z hz
    have hpay := comparison_payment q J D k hD
    have hc' := log_derivative_error_of_certified_box m J L H D hm hL hD hHJ hc _ hpay.1 herr hz
    refine ⟨hc'.1, hc'.2.trans ?_⟩
    have hpay' := hpay.2
    unfold comparisonCost at hpay'
    push_cast [q] at hpay'
    exact hpay'

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticSplitLogDerivative
