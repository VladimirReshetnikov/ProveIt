import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.OrderedDirichletSeries
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedRadiusChoice
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# Disk norm inputs for the one-sided nonprincipal approximant

The mean-zero Abel tail gives the sphere bound on the original disks.
On the line of real part two, a direct telescoping absolute bound on
the Dirichlet terms gives the center margin uniformly in the height.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalApproximantDiskBounds

open Filter Metric Set MeasureTheory
open scoped BigOperators Topology Interval
open OneSidedSplitPolynomial OneSidedRadiusChoice OneSidedLeftMesh OneSidedLocalMajorant

private theorem term_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 0 ≤ z.re) (k : ℕ) :
    ‖LSeries.term (χ ·) z (k+1)‖ ≤ 1 := by
  rw [LSeries.norm_term_eq,if_neg (Nat.succ_ne_zero k)]
  have h := Real.one_le_rpow (show (1 : ℝ) ≤ ((k+1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos k) hz
  exact (div_le_one (zero_lt_one.trans_le h)).2 ((χ.norm_le_one _).trans h)

/-- Uniform magnitude from one whole period and the checked mean-zero Abel tail. -/
theorem norm_on_positive_half_plane {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : δ ≤ z.re) {B : ℝ} (hzB : ‖z‖ ≤ B) :
    ‖χ.LFunction z‖ ≤ (q : ℕ)*(1+B/δ) := by
  let P := ∑ i ∈ Finset.range q, LSeries.term (χ ·) z (i+1)
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hB : 0 ≤ B := (norm_nonneg _).trans hzB
  have hsum : ‖P‖ ≤ (q : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.range q) (fun i _ => term_norm_le χ (by linarith) i)
  have ht := OrderedDirichletSeries.norm_LFunction_sub_prefix_le_of_dvd (χ : ZMod q → ℂ) 1
    (χ.sum_eq_zero_of_ne_one hχ) (fun a => χ.norm_le_one a)
    hδ hz hzB hq dvd_rfl
  have hqp : (q : ℝ)^(-δ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hq) (neg_nonpos.2 hδ.le)
  have htail : ‖χ.LFunction z-P‖ ≤ (q : ℝ)*(B/δ) := by
    refine ht.trans ?_
    calc
      _ ≤ (q : ℝ)*1*B*(1/δ) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ ‖χ.LFunction z-P‖+‖P‖ := norm_le_norm_sub_add _ _
    _ ≤ (q : ℝ)*(B/δ)+q := add_le_add htail hsum
    _ = _ := by ring

theorem norm_on_positive_disk {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {z : ℂ} (hz : 1/32 ≤ z.re) {B : ℝ} (hzB : ‖z‖ ≤ B) :
    ‖χ.LFunction z‖ ≤ (q : ℕ)*(1+32*B) := by
  convert norm_on_positive_half_plane χ hχ (by norm_num : 0 < (1/32 : ℝ)) hz hzB using 1; ring

private theorem term_at_two_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : z.re = 2) {k : ℕ} (hk : 0 < k) :
    ‖LSeries.term (χ ·) z k‖ ≤ 1/(k : ℝ)^2 := by
  rw [LSeries.norm_term_eq,if_neg hk.ne',hz,show (2 : ℝ) = (↑(2 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
  exact div_le_div_of_nonneg_right (χ.norm_le_one _) (sq_nonneg _)

private theorem translate_tail_sum (N : ℕ) :
    (∑ i ∈ Finset.range N, (1/((i : ℝ)+2)-1/((i : ℝ)+3))) = 1/2-1/((N : ℝ)+2) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Nat.cast_succ]
    rw [show (n : ℝ)+1+2 = (n : ℝ)+3 by ring]
    ring

/-- On the exact center line, the first coefficient dominates the
complete remaining Dirichlet series by at least one quarter. -/
theorem norm_at_two_character {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : z.re = 2) :
    1/4 ≤ ‖χ.LFunction z‖ := by
  let T := LSeries.term (χ ·) z
  have ht1 : T 1 = 1 := by simp [T]
  have htail (N : ℕ) :
      ‖(∑ i ∈ Finset.range (N+2), T (i+1)) - 1‖ ≤ 3/4 := by
    have heq : (∑ i ∈ Finset.range (N+2), T (i+1))-1 =
        (∑ i ∈ Finset.range N, T (i+3)) + T 2 := by
      rw [show N+2 = (N+1)+1 from rfl, Finset.sum_range_succ', Finset.sum_range_succ', ht1]
      simp
    rw [heq]
    calc
      _ ≤ ‖∑ i ∈ Finset.range N, T (i+3)‖+‖T 2‖ := norm_add_le _ _
      _ ≤ (∑ i ∈ Finset.range N, ‖T (i+3)‖)+1/(2 : ℝ)^2 :=
        add_le_add (norm_sum_le _ _) (by exact term_at_two_norm_le χ hz (by decide : 0 < (2 : ℕ)))
      _ ≤ (∑ i ∈ Finset.range N, (1/((i : ℝ)+2)-1/((i : ℝ)+3)))+1/(2 : ℝ)^2 := by
        refine _root_.add_le_add ?_ le_rfl
        refine Finset.sum_le_sum fun i _ => ?_
        have hp : 0 < (i : ℝ)+2 := by positivity
        have hp' : 0 < (i : ℝ)+3 := by positivity
        have h := term_at_two_norm_le χ hz (show 0 < i+3 by omega)
        push_cast at h
        refine h.trans ?_
        field_simp
        nlinarith
      _ ≤ 3/4 := by
        rw [translate_tail_sum]
        linarith [show 0 ≤ 1/((N : ℝ)+2) by positivity]
  have hz' : 1 < z.re := by rw [hz]; norm_num
  have ht0 := (χ.LSeriesSummable_of_one_lt_re hz').hasSum.tendsto_sum_nat
  have ht : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N, T (i+1)) atTop (nhds (χ.LFunction z)) := by
    rw [χ.LFunction_eq_LSeries hz', LSeries]
    convert ht0.comp (tendsto_add_atTop_nat 1) using 1
    funext N
    change _ = ∑ i ∈ Finset.range (N+1), T i
    rw [Finset.sum_range_succ']
    change _ = (∑ i ∈ Finset.range N, T (i+1))+T 0
    simp [T]
  have hl := ((ht.comp (tendsto_add_atTop_nat 2)).sub_const 1).norm
  have hdist : ‖χ.LFunction z-1‖ ≤ 3/4 :=
    le_of_tendsto hl (Eventually.of_forall htail)
  have h := norm_sub_norm_le (1 : ℂ) (χ.LFunction z)
  rw [norm_one,norm_sub_rev] at h
  linarith

/-- Compatibility with the nonprincipal disk receiver. -/
theorem norm_at_two {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (_hχ : χ ≠ 1) {z : ℂ} (hz : z.re = 2) : 1/4 ≤ ‖χ.LFunction z‖ :=
  norm_at_two_character χ hz

/-- The two original disk inputs follow from the nonprincipal Dirichlet function
and the value error of the presented approximant. -/
theorem approximant_disk_inputs {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (j : ℕ) (P : Polynomial ℂ)
    (c : ℂ) (hc : c.re = 2) (hc' : |c.im| ≤ (j : ℝ)+1/2)
    (hApprox : ∀ z ∈ closedBall c (63/32), ‖P.eval z-χ.LFunction z‖ ≤ 1/8) :
    (∀ z ∈ sphere c (63/32), ‖P.eval z‖ ≤ 200*(q : ℕ)*(j+8)^2) ∧
      (1/8 : ℝ) ≤ ‖P.eval c‖ := by
  constructor
  · intro z hz
    have hn : ‖z-c‖ = 63/32 := by simpa only [mem_sphere,dist_eq_norm] using hz
    have hre := Complex.abs_re_le_norm (z-c)
    rw [Complex.sub_re,hc,hn] at hre
    have hzre : (1/32 : ℝ) ≤ z.re := by linarith [(abs_le.1 hre).1]
    have hcn : ‖c‖ ≤ (j : ℝ)+5/2 := by
      have hb := Complex.norm_le_abs_re_add_abs_im c
      rw [hc,abs_of_pos (by norm_num : (0 : ℝ)<2)] at hb
      linarith
    have hzn : ‖z‖ ≤ (j : ℝ)+8 := by
      have hb := norm_le_norm_sub_add z c
      rw [hn] at hb
      linarith
    have hL := norm_on_positive_disk χ hχ hzre hzn
    have herr := hApprox z (mem_closedBall.2 (mem_sphere.1 hz).le)
    have hP := norm_le_norm_sub_add (P.eval z) (χ.LFunction z)
    have hq : (1 : ℝ) ≤ (q : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hj : (8 : ℝ) ≤ (j : ℝ)+8 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hcoef : (1+32*((j : ℝ)+8)) + 1/8 ≤ 200*((j : ℝ)+8)^2 := by nlinarith
    have hpay := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ ((q : ℕ) : ℝ) by positivity)
    nlinarith
  · have hL := norm_at_two χ hχ hc
    have herr := hApprox c (mem_closedBall_self (by norm_num))
    have h := norm_sub_norm_le (χ.LFunction c) (P.eval c)
    rw [norm_sub_rev] at h
    linarith

/-- The left-line bound from one presented split approximant
whose value error is paid on all the original disks. The radius choices,
local bounds, and rational abscissa are discharged by the previous receivers. -/
theorem select_weighted_phi_of_nonprincipal_approximation {ι β : Type*} [DecidableEq ι]
    (s : Finset ι) (bins : Finset β) (α : ι → ℂ) (leading : ℂ)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (J Y : ℕ)
    (bottom weight : β → ℝ) (index : β → ℕ) (center : β → ℂ)
    (hw : ∀ b ∈ bins, 0 ≤ weight b)
    (hcre : ∀ b ∈ bins, (center b).re = 2)
    (hcim : ∀ b ∈ bins, (center b).im = bottom b+1/2)
    (hheight : ∀ b ∈ bins, |(center b).im| ≤ (index b : ℝ)+1/2)
    (hApprox : ∀ b ∈ bins, ∀ z ∈ closedBall (center b) (63/32),
      ‖(splitPolynomial s α leading).eval z-χ.LFunction z‖ ≤ 1/8) :
    let N := meshDivisions s.card J Y
    ∃ i ≤ N, (∀ j ∈ s, safetyRadius s.card < |abscissa N i-(α j).re|) ∧
      (∑ b ∈ bins, weight b*(∫ t in bottom b..(bottom b+1),
        ‖phi s α leading 0 ⟨abscissa N i,t⟩‖)) ≤
          2800*(∑ b ∈ bins, weight b*Real.log (1600*((q : ℕ) : ℝ)*(index b+8)^2)) := by
  have hInputs (b : β) (hb : b ∈ bins) :=
    approximant_disk_inputs χ hχ (index b) (splitPolynomial s α leading) (center b)
      (hcre b hb) (hheight b hb) (hApprox b hb)
  exact select_weighted_phi_from_disks s bins α leading 0 q J Y (Nat.pos_of_ne_zero (NeZero.ne q)) (by simp)
    bottom weight index center hw hcre hcim (fun b hb => (hInputs b hb).1)
    (fun b hb => (hInputs b hb).2)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalApproximantDiskBounds
