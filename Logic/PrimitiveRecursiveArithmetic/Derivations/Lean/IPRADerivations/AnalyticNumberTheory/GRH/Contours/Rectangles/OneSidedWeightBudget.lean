import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedKernelBins
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Total of the one-sided contour's unit-bin charges

The small bins use the harmonic-sum estimate. In the tail we compare the
relative height to the transition height and integrate two decreasing
powers.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedWeightBudget

open MeasureTheory Set
open QuarticTaylorContour (weight bins)
open scoped BigOperators

/-- The logarithmic disk charge for the (j)th bin. -/
noncomputable def charge (q j : ℕ) : ℝ :=
  Real.log (1600*(q : ℝ)*(j+8)^2)

private theorem charge_nonneg {q : ℕ} (hq : 0 < q) (j : ℕ) : 0 ≤ charge q j := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hj1 : (1 : ℝ) ≤ (j : ℝ)+8 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  apply Real.log_nonneg
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hq1)
    (one_le_pow₀ hj1)

private theorem charge_mono {q : ℕ} (hq : 0 < q) : Monotone (charge q) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 hq
  intro j k hjk
  have hjk' : (j : ℝ)+8 ≤ (k : ℝ)+8 := by exact_mod_cast Nat.add_le_add_right hjk 8
  unfold charge
  exact Real.log_le_log (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hjk' 2) (by positivity))

private theorem weight_nonneg (H j : ℕ) : 0 ≤ weight H j := by
  unfold weight
  split
  · norm_num
  · split <;> positivity

private theorem harmonic_head_le (H : ℕ) :
    (∑ j ∈ Finset.Ico 1 H, (j : ℝ)⁻¹) ≤ 1+Real.log H := by
  have hs : Finset.Ico 1 H ⊆ Finset.Icc 1 H := by
    intro i hi
    have h := Finset.mem_Ico.1 hi
    exact Finset.mem_Icc.2 ⟨h.1,h.2.le⟩
  calc
    _ ≤ ∑ j ∈ Finset.Icc 1 H, (j : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ = (harmonic H : ℝ) := by
      simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    _ ≤ _ := harmonic_le_one_add_log H

private theorem weighted_head_le {q H : ℕ} (hq : 0 < q) (hH : 0 < H) :
    (∑ j ∈ Finset.range H, weight H j*charge q j) ≤
      (10+2*Real.log H)*charge q H := by
  rw [Finset.sum_range_eq_add_Ico _ hH]
  have hD : 0 ≤ charge q H := charge_nonneg hq _
  have hzero : weight H 0*charge q 0 ≤ 8*charge q H := by
    rw [weight,if_pos rfl]
    exact mul_le_mul_of_nonneg_left (charge_mono hq (Nat.zero_le H)) (by norm_num)
  have ht :
      (∑ j ∈ Finset.Ico 1 H, weight H j*charge q j) ≤
        (2*charge q H)*(1+Real.log H) := by
    calc
      _ ≤ ∑ j ∈ Finset.Ico 1 H, (2*charge q H)*(j : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_Ico.1 hj
        have hj₀ : j ≠ 0 := Nat.ne_of_gt hj'.1
        rw [weight,if_neg hj₀,if_pos hj'.2]
        exact (mul_le_mul_of_nonneg_left (charge_mono hq hj'.2.le) (by positivity)).trans_eq
          (by ring)
      _ = (2*charge q H)*(∑ j ∈ Finset.Ico 1 H, (j : ℝ)⁻¹) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_head_le H) (by positivity)
  exact (add_le_add hzero ht).trans_eq (by ring)

private theorem log_le_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hlog2 := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
  have h := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt x/2 by positivity)
  rw [Real.log_div hs.ne' (by norm_num)] at h
  conv_lhs => rw [← Real.sq_sqrt hx.le,Real.log_pow]
  push_cast
  linarith

private theorem charge_le_scaled {q H j : ℕ} (hq : 0 < q) (hH : 0 < H) (hj : H ≤ j) :
    charge q j ≤ charge q H+2*Real.sqrt ((j : ℝ)/H) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hH0 : (0 : ℝ) < H := Nat.cast_pos.2 hH
  have hj0 : (0 : ℝ) < j := Nat.cast_pos.2 (hH.trans_le hj)
  have hj' : (H : ℝ) ≤ j := by exact_mod_cast hj
  have hratio : ((j : ℝ)+8)/((H : ℝ)+8) ≤ (j : ℝ)/H := by
    apply (div_le_div_iff₀ (by positivity) hH0).2
    nlinarith only [hj']
  have h₁ := Real.log_le_log (show 0 < ((j : ℝ)+8)/((H : ℝ)+8) by positivity) hratio
  rw [Real.log_div (by positivity) (by positivity)] at h₁
  have h₂ := log_le_sqrt (show 0 < (j : ℝ)/H by positivity)
  have hExpand (n : ℕ) :
      charge q n = Real.log (1600*(q : ℝ))+2*Real.log ((n : ℝ)+8) := by
    rw [charge,Real.log_mul (by positivity) (by positivity),Real.log_pow]
    norm_num
  rw [hExpand j,hExpand H]
  linarith only [h₁,h₂]

private theorem sum_Ico_scaled_rpow_le {H N : ℕ} (hH : 0 < H) (hHN : H ≤ N)
    {p : ℝ} (hp : p < -1) :
    (∑ j ∈ Finset.Ico H N, ((j : ℝ)/(H : ℝ))^p) ≤ 1+(H : ℝ)/(-p-1) := by
  let f := fun t : ℝ => (t/(H : ℝ))^p
  have hH0 : (0 : ℝ) < H := Nat.cast_pos.2 hH
  have hratio (t : ℝ) (ht : t ∈ Ioi (H : ℝ)) : f t = t^p/(H : ℝ)^p :=
    Real.div_rpow (hH0.trans ht).le hH0.le p
  have hi : IntegrableOn f (Ioi (H : ℝ)) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt hp hH0).div_const ((H : ℝ)^p))
      (fun t ht => (hratio t ht).symm) measurableSet_Ioi
  have hent : (∫ t in Ioi (H : ℝ), f t) = (H : ℝ)/(-p-1) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hratio,integral_div,integral_Ioi_rpow_of_lt hp hH0,
      Real.rpow_add_one hH0.ne']
    have hp0 : p+1 ≠ 0 := by linarith
    have hp0' : -p-1 ≠ 0 := by linarith
    field_simp [(Real.rpow_pos_of_pos hH0 p).ne',hp0,hp0']
    ring
  have hanti : AntitoneOn f (Icc (H : ℝ) (N : ℝ)) := by
    intro x hx t _ hxt
    exact Real.rpow_le_rpow_of_nonpos (div_pos (hH0.trans_le hx.1) hH0)
      (div_le_div_of_nonneg_right hxt hH0.le) (by linarith)
  have hnon : ∀ t ∈ Ioi (H : ℝ), 0 ≤ f t := by
    intro t ht
    exact Real.rpow_nonneg (div_nonneg (hH0.trans ht).le hH0.le) p
  have hfH : f (H : ℝ) = 1 := by
    dsimp [f]
    rw [div_self hH0.ne',Real.one_rpow]
  have hsum := AntitoneOn.sum_Ico_le_integral hanti hi hnon
  change (∑ j ∈ Finset.Ico H N, f j) ≤ _
  calc
    _ ≤ ∑ j ∈ Finset.Ico H (N+1), f j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (Nat.le_succ N))
        (fun j _ _ => Real.rpow_nonneg (by positivity) _)
    _ = 1+∑ j ∈ Finset.Ico H N, f ((j+1 : ℕ) : ℝ) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hHN),hfH,← Finset.sum_Ico_add']
    _ ≤ 1+∫ t in Ioi (H : ℝ), f t := _root_.add_le_add_right hsum 1
    _ = _ := by rw [hent]

private theorem weighted_tail_le {q H N : ℕ} (hq : 0 < q) (hH : 10 ≤ H) (hHN : H ≤ N) :
    (∑ j ∈ Finset.Ico H N, weight H j*charge q j) ≤ 5*charge q H+17 := by
  let A := (4 : ℝ)/(H : ℝ)
  let B := (8 : ℝ)/(H : ℝ)
  let x := fun j : ℕ => (j : ℝ)/(H : ℝ)
  have hH₀ : 0 < H := (by decide : 0 < 10).trans_le hH
  have hH0 : (0 : ℝ) < H := Nat.cast_pos.2 hH₀
  have hD : 0 ≤ charge q H := charge_nonneg hq _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hH' : (10 : ℝ) ≤ H := by exact_mod_cast hH
  have hsumA : (∑ j ∈ Finset.Ico H N, (x j)^(-2 : ℝ)) ≤ 1+(H : ℝ) := by
    have he : (H : ℝ)/(-(-2 : ℝ)-1) = H := by ring
    simpa only [x,he] using sum_Ico_scaled_rpow_le hH₀ hHN (p := -2) (by norm_num)
  have hsumB : (∑ j ∈ Finset.Ico H N, (x j)^(-3/2 : ℝ)) ≤ 1+2*(H : ℝ) := by
    have he : (H : ℝ)/(-(-3/2 : ℝ)-1) = 2*(H : ℝ) := by ring
    simpa only [x,he] using sum_Ico_scaled_rpow_le hH₀ hHN (p := -3/2) (by norm_num)
  have hpoint (j : ℕ) (hj : j ∈ Finset.Ico H N) :
      weight H j*charge q j ≤ (A*charge q H)*(x j)^(-2 : ℝ)+B*(x j)^(-3/2 : ℝ) := by
    have hj' := (Finset.mem_Ico.1 hj).1
    have hj0 : 0 < j := hH₀.trans_le hj'
    have hj0' : 0 < (j : ℝ) := Nat.cast_pos.2 hj0
    have hx0 : 0 < x j := div_pos hj0' hH0
    have hw : weight H j = A*(x j)^(-2 : ℝ) := by
      rw [weight,if_neg hj0.ne',if_neg (_root_.not_lt_of_ge hj'),Real.rpow_neg hx0.le,Real.rpow_two]
      dsimp [A,x]
      field_simp
    rw [hw]
    refine (mul_le_mul_of_nonneg_left (charge_le_scaled hq hH₀ hj') (by positivity)).trans_eq ?_
    have hxpow : (x j)^(-2 : ℝ)*Real.sqrt (x j) = (x j)^(-3/2 : ℝ) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_add hx0,show (-2 : ℝ)+1/2 = -3/2 by norm_num]
    have hAB : 2*A = B := by dsimp [A,B]; ring
    calc
      _ = (A*charge q H)*(x j)^(-2 : ℝ)+(2*A)*((x j)^(-2 : ℝ)*Real.sqrt (x j)) := by ring
      _ = _ := by rw [hAB,hxpow]
  have hA' : A*(1+(H : ℝ)) ≤ 5 := by
    dsimp [A]
    calc
      _ = 4*(1+(H : ℝ))/(H : ℝ) := by ring
      _ ≤ _ := (div_le_iff₀ hH0).2 (by linarith)
  have hB' : B*(1+2*(H : ℝ)) ≤ 17 := by
    dsimp [B]
    calc
      _ = 8*(1+2*(H : ℝ))/(H : ℝ) := by ring
      _ ≤ _ := (div_le_iff₀ hH0).2 (by linarith)
  calc
    _ ≤ ∑ j ∈ Finset.Ico H N, ((A*charge q H)*(x j)^(-2 : ℝ)+B*(x j)^(-3/2 : ℝ)) :=
      Finset.sum_le_sum hpoint
    _ = (A*charge q H)*(∑ j ∈ Finset.Ico H N, (x j)^(-2 : ℝ)) +
        B*(∑ j ∈ Finset.Ico H N, (x j)^(-3/2 : ℝ)) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    _ ≤ (A*charge q H)*(1+(H : ℝ))+B*(1+2*(H : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hsumA (mul_nonneg hA hD))
        (mul_le_mul_of_nonneg_left hsumB hB)
    _ = (A*(1+(H : ℝ)))*charge q H+B*(1+2*(H : ℝ)) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hA' hD) hB'

/-- A uniform numerical bound with the transition charge and harmonic
factor kept explicit. -/
theorem weighted_bins_le_transition {q H J : ℕ} (hq : 0 < q) (hH : 10 ≤ H) :
    (∑ j ∈ Finset.range (J+1), weight H j*charge q j) ≤
      (15+2*Real.log H)*charge q H+17 := by
  let N := max H (J+1)
  have hH₀ : 0 < H := (by decide : 0 < 10).trans_le hH
  have hsub : Finset.range (J+1) ⊆ Finset.range N :=
    Finset.range_mono (le_max_right _ _)
  calc
    _ ≤ ∑ j ∈ Finset.range N, weight H j*charge q j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ =>
        mul_nonneg (weight_nonneg H j) (charge_nonneg hq j))
    _ = (∑ j ∈ Finset.range H, weight H j*charge q j) +
        (∑ j ∈ Finset.Ico H N, weight H j*charge q j) :=
      (Finset.sum_range_add_sum_Ico _ (le_max_left _ _)).symm
    _ ≤ (10+2*Real.log H)*charge q H+(5*charge q H+17) :=
      add_le_add (weighted_head_le hq hH₀) (weighted_tail_le hq hH (le_max_left _ _))
    _ = _ := by ring

/-- The original scalar budget for the unsigned height index. -/
theorem weighted_bins_le (H J q : ℕ) (L : ℝ) (hq : 0 < q) (hH : 10 ≤ H)
    (hL : 8 ≤ L) (hd : charge q H ≤ 3*L) (hlog : Real.log H ≤ L/2) :
    (∑ j ∈ Finset.range (J+1), weight H j*charge q j) ≤ (41/4)*L^2 := by
  have hD := charge_nonneg hq H
  have hshape : 15+2*Real.log H ≤ 15+L := by linarith
  refine (weighted_bins_le_transition hq hH).trans ?_
  calc
    _ ≤ (15+L)*charge q H+17 :=
      add_le_add (mul_le_mul_of_nonneg_right hshape hD) le_rfl
    _ ≤ (15+L)*(3*L)+17 :=
      add_le_add (mul_le_mul_of_nonneg_left hd (by linarith)) le_rfl
    _ ≤ _ := by nlinarith only [hL,mul_nonneg (show 0 ≤ L-8 by linarith) (show 0 ≤ L by linarith)]

/-- Both signs contribute the same scalar height budget. -/
theorem weighted_signed_bins_le (H J q : ℕ) (L : ℝ) (hq : 0 < q) (hH : 10 ≤ H)
    (hL : 8 ≤ L) (hd : charge q H ≤ 3*L) (hlog : Real.log H ≤ L/2) :
    (∑ v ∈ bins J, weight H v.1*charge q v.1) ≤ (41/2)*L^2 := by
  have he : (∑ v ∈ bins J, weight H v.1*charge q v.1) =
      2*(∑ j ∈ Finset.range (J+1), weight H j*charge q j) := by
    calc
      _ = ∑ j ∈ Finset.range (J+1), ∑ _b ∈ (Finset.univ : Finset Bool), weight H j*charge q j :=
        Finset.sum_product' _ _ (fun j _ => weight H j*charge q j)
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
  rw [he]
  linarith only [weighted_bins_le H J q L hq hH hL hd hlog]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedWeightBudget
