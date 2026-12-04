import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.RegularizedZetaPartialSums
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Exact continuation and tail of the corrected principal partial sums
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RegularizedZetaPartialSums

open Complex Filter MeasureTheory Metric Set DirichletCharacter
open scoped BigOperators Topology

private theorem summable_shifted_power {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun N : ℕ => ((N : ℝ)+1)^(-δ-1)) := by
  simpa only [Nat.cast_add,Nat.cast_one] using
    ((summable_nat_add_iff 1).2 ((Real.summable_nat_rpow).2 (show -δ-1 < -1 by linarith)))

theorem summable_increment {z : ℂ} (hz : 0 < z.re) :
    Summable (fun N : ℕ => increment N z) :=
  Summable.of_norm_bounded
    ((summable_shifted_power hz).mul_left (‖z-1‖*‖z‖)) (fun N => norm_increment_le N hz)

/-- The limit is entire locally on the right half-plane by the summable
real majorant on each bounded neighborhood. -/
noncomputable def correctedZeta (z : ℂ) : ℂ := 1+∑' N : ℕ, increment N z

theorem differentiableOn_correctedZeta : DifferentiableOn ℂ correctedZeta {z : ℂ | 0 < z.re} := by
  intro z hz
  change 0 < z.re at hz
  let δ := z.re/2
  let B := ‖z‖+1
  let U := {w : ℂ | δ < w.re} ∩ ball (0 : ℂ) B
  have hδ : 0 < δ := half_pos hz
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_re).inter isOpen_ball
  have hzU : z ∈ U := by
    refine ⟨?_,?_⟩
    · change z.re/2 < z.re
      linarith
    · rw [mem_ball,dist_zero_right]
      dsimp only [B]
      linarith
  have hm := (summable_shifted_power hδ).mul_left ((B+1)*B)
  have hs : DifferentiableOn ℂ (fun w => ∑' i : ℕ, increment i w) U := by
    apply differentiableOn_tsum_of_summable_norm hm
      (fun i => (differentiable_increment i).differentiableOn) hU
    intro i w hw
    have hre : δ < w.re := hw.1
    have hwB : ‖w‖ < B := by simpa only [mem_ball,dist_zero_right] using hw.2
    have hsub : ‖w-1‖ ≤ B+1 := by
      exact (norm_sub_le w 1).trans (by rw [norm_one]; linarith)
    have hcoeff : ‖w-1‖*‖w‖ ≤ (B+1)*B :=
      mul_le_mul hsub hwB.le (norm_nonneg _) (by positivity)
    have hpow : ((i : ℝ)+1)^(-w.re-1) ≤ ((i : ℝ)+1)^(-δ-1) :=
      Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by linarith)
    exact (norm_increment_le i (hδ.trans hre)).trans
      (mul_le_mul hcoeff hpow (Real.rpow_nonneg (by positivity) _) (by positivity))
  exact ((differentiableAt_const _).add (hs.differentiableAt (hU.mem_nhds hzU))).differentiableWithinAt

theorem sum_increments (N : ℕ) (z : ℂ) :
    (∑ i ∈ Finset.range N, increment i z) = partialSum N z-1 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ,ih,increment]; ring

theorem tendsto_partialSum {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun N : ℕ => partialSum N z) atTop (nhds (correctedZeta z)) := by
  have hh := (summable_increment hz).hasSum.tendsto_sum_nat.const_add 1
  exact hh.congr (fun N => by rw [sum_increments]; ring)

private theorem correctedZeta_eq_regularized_character_of_one_lt_re {z : ℂ} (hz : 1 < z.re) :
    correctedZeta z = LFunctionTrivChar₁ 1 z := by
  have hz₀ : 0 < z.re := zero_lt_one.trans hz
  have hz1 : z ≠ 1 := by
    intro he
    rw [he,Complex.one_re] at hz
    exact (_root_.lt_irrefl (1 : ℝ)) hz
  have hseries : HasSum (fun n : ℕ => (((n : ℝ)+1 : ℝ) : ℂ)^(-z)) (riemannZeta z) := by
    have hs := (Real.summable_nat_rpow).2 (show -z.re < -1 by linarith)
    have hs' : Summable (fun n : ℕ => ((n : ℝ)+1)^(-z.re)) := by
      simpa only [Nat.cast_add,Nat.cast_one] using ((summable_nat_add_iff 1).2 hs)
    have hC : Summable (fun n : ℕ => (((n : ℝ)+1 : ℝ) : ℂ)^(-z)) := by
      apply Summable.of_norm_bounded hs'
      intro n
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),Complex.neg_re]
    have hZ : riemannZeta z = ∑' n : ℕ, (((n : ℝ)+1 : ℝ) : ℂ)^(-z) := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz]
      apply tsum_congr
      intro n
      simp only [Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,Complex.cpow_neg,one_div]
    rw [hZ]
    exact hC.hasSum
  have hpower : Tendsto (fun N : ℕ => (((N : ℝ)+1 : ℝ) : ℂ)^(1-z)) atTop (nhds 0) := by
    have hbase : Tendsto (fun N : ℕ => (N : ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have hr := (tendsto_rpow_neg_atTop (show 0 < z.re-1 by linarith)).comp hbase
    apply tendsto_zero_iff_norm_tendsto_zero.2
    refine hr.congr (fun N => ?_)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),Complex.sub_re,Complex.one_re]
    change ((N : ℝ)+1)^(-(z.re-1)) = ((N : ℝ)+1)^(1-z.re)
    rw [neg_sub]
  have hpart := (hseries.tendsto_sum_nat.const_mul (z-1)).add hpower
  have hpart' : Tendsto (fun N : ℕ => partialSum N z) atTop
      (nhds ((z-1)*riemannZeta z)) := by
    simpa only [partialSum,add_zero] using hpart
  rw [LFunctionTrivChar₁,Function.update_of_ne hz1,LFunctionTrivChar_eq_mul_riemannZeta (N := 1) hz1,
    Nat.primeFactors_one,Finset.prod_empty,one_mul]
  exact tendsto_nhds_unique (tendsto_partialSum hz₀) hpart'

/-- The concrete entire partial sums converge to the actual normalized
principal zeta function at each point of the right half-plane. -/
theorem correctedZeta_eq_regularized_character {z : ℂ} (hz : 0 < z.re) :
    correctedZeta z = LFunctionTrivChar₁ 1 z := by
  let U := {w : ℂ | 0 < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hconn : IsPreconnected U :=
    ((convex_Ioi (0 : ℝ)).linear_preimage (Complex.reCLM : ℂ →ₗ[ℝ] ℝ)).isPreconnected
  have ht : (2 : ℂ) ∈ U := by change 0 < (2 : ℂ).re; norm_num
  have hfg : correctedZeta =ᶠ[nhds (2 : ℂ)] LFunctionTrivChar₁ 1 :=
    eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num))
      (fun _ hw => correctedZeta_eq_regularized_character_of_one_lt_re hw)
  exact (differentiableOn_correctedZeta.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
    ((differentiable_LFunctionTrivChar₁ 1).differentiableOn.analyticOnNhd hU) hconn ht hfg hz

/-- Explicit error for each nonzero truncation length. -/
theorem partialSum_error_le (N : ℕ) (hN : 0 < N) {z : ℂ} (hz : 0 < z.re) :
    ‖LFunctionTrivChar₁ 1 z-partialSum N z‖ ≤
      ‖z-1‖*‖z‖*((N : ℝ)^(-z.re)/z.re) := by
  let δ := z.re
  let C := ‖z-1‖*‖z‖
  let f := fun u : ℝ => u^(-δ-1)
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hsum := summable_increment hz
  have htail : Summable (fun n : ℕ => increment (n+N) z) :=
    ((summable_nat_add_iff N).2 hsum)
  have hdiff : LFunctionTrivChar₁ 1 z-partialSum N z = ∑' n : ℕ, increment (n+N) z := by
    rw [← correctedZeta_eq_regularized_character hz,correctedZeta,
      ← hsum.sum_add_tsum_nat_add N, sum_increments]
    ring
  have hi : IntegrableOn f (Ioi (N : ℝ)) := integrableOn_Ioi_rpow_of_lt (by dsimp [δ]; linarith) hN₀
  have ha : AntitoneOn f (Ici (N : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (hN₀.trans_le hx) hxy (by dsimp [δ]; linarith)
  have hb (u : ℝ) (hu : u ∈ Ioi (N : ℝ)) : 0 ≤ f u :=
    Real.rpow_nonneg (hN₀.trans hu).le _
  have htest := AntitoneOn.tsum_comp_add_le_integral N ha hi hb
  have hval : (∫ u : ℝ in Ioi (N : ℝ), f u) = (N : ℝ)^(-δ)/δ := by
    unfold f
    rw [integral_Ioi_rpow_of_lt (by dsimp [δ]; linarith) hN₀,
      show -δ-1+1 = -δ by ring, div_neg, neg_div, neg_neg]
  have hmaj := ((summable_nat_add_iff N).2 (summable_shifted_power hz)).mul_left C
  rw [hdiff]
  refine (norm_tsum_le_tsum_norm htail.norm).trans ?_
  calc
    _ ≤ ∑' n : ℕ, C*f ((n+N+1 : ℕ) : ℝ) := by
      refine Summable.tsum_le_tsum (fun n => ?_) htail.norm ?_
      · simpa only [C,f,δ,Nat.cast_add,Nat.cast_one] using norm_increment_le (n+N) hz
      · simpa only [f,δ,Nat.cast_add,Nat.cast_one,add_assoc] using hmaj
    _ = C*∑' n : ℕ, f ((n+N+1 : ℕ) : ℝ) := by rw [tsum_mul_left]
    _ ≤ C*((N : ℝ)^(-δ)/δ) := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp only [C]; positivity)
      rw [← hval]
      exact htest

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RegularizedZetaPartialSums
