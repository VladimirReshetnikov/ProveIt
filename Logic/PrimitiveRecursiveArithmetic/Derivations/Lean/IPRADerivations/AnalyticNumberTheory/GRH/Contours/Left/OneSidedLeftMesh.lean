import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedPoleAverage
import Mathlib.MeasureTheory.Integral.Average

/-!
# The finite abscissa selection used by the one-sided contour

Remove a small real interval around each listed root. The average on the
retained region gives a low-cost separated line. A floor rounds this
line to the explicitly stated mesh, with separate space and cost
budgets.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedLeftMesh

open MeasureTheory Set OneSidedPoleAverage
open scoped ENNReal NNReal Interval BigOperators

/-- The permitted interval for the original left abscissa. -/
def window : Set ℝ := Icc (1/4) (3/8)

/-- A common pole separation radius determined by the number of all roots. -/
noncomputable def safetyRadius (n : ℕ) : ℝ := (1024*((n : ℝ)+1))⁻¹

theorem safetyRadius_pos (n : ℕ) : 0 < safetyRadius n := by
  unfold safetyRadius
  positivity

private def excluded {ι : Type*} (s : Finset ι) (α : ι → ℂ) : Set ℝ :=
  ⋃ i ∈ s, Icc ((α i).re-2*safetyRadius s.card) ((α i).re+2*safetyRadius s.card)

private theorem excluded_volume {ι : Type*} (s : Finset ι) (α : ι → ℂ) :
    (volume : Measure ℝ).real (excluded s α) ≤ 1/256 := by
  let η := safetyRadius s.card
  have hη : 0 < η := safetyRadius_pos s.card
  calc
    _ ≤ ∑ i ∈ s, (volume : Measure ℝ).real (Icc ((α i).re-2*η) ((α i).re+2*η)) :=
      measureReal_biUnion_finset_le s _
    _ = (s.card : ℝ)*(4*η) := by
      have h (i : ι) : (volume : Measure ℝ).real (Icc ((α i).re-2*η) ((α i).re+2*η)) = 4*η := by
        rw [measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
        ring
      simp [h,nsmul_eq_mul]
    _ ≤ 1/256 := by
      dsimp [η,safetyRadius]
      field_simp
      nlinarith

/-- If the cost on the entire left window has mean at most (M), a line
separated from all the listed roots by more than (2η) has cost at most (7M/4). -/
theorem separated_low_cost {ι : Type*} (s : Finset ι) (α : ι → ℂ) (f : ℝ → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hf : IntegrableOn f window) (hf0 : 0 ≤ᵐ[(volume : Measure ℝ).restrict window] f)
    (hmean : 8*(∫ c in window, f c) ≤ M) :
    ∃ c ∈ window, (∀ i ∈ s, 2*safetyRadius s.card < |c-(α i).re|) ∧ f c ≤ (7/4)*M := by
  let E := excluded s α
  let A := window \ E
  let η := safetyRadius s.card
  have hfinite : (volume : Measure ℝ) E ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr (fun _ _ => ?_)) (measure_biUnion_finset_le s _)
    simp [Real.volume_Icc]
  have hwin : (volume : Measure ℝ).real window = 1/8 := by
    norm_num [window,measureReal_def,Real.volume_Icc]
  have hwinfin : (volume : Measure ℝ) window ≠ ∞ := by simp [window,Real.volume_Icc]
  have hvol : (31/256 : ℝ) ≤ (volume : Measure ℝ).real A := by
    have h := le_measureReal_sdiff (μ := (volume : Measure ℝ)) (s₁ := window) (s₂ := E) hfinite
    rw [hwin] at h
    linarith [excluded_volume s α]
  have hAfin : (volume : Measure ℝ) A ≠ ∞ := measure_ne_top_of_subset sdiff_subset hwinfin
  have hApos : 0 < (volume : Measure ℝ).real A := by linarith
  have hA0 : (volume : Measure ℝ) A ≠ 0 := by
    intro h
    simp [measureReal_def,h] at hApos
  obtain ⟨c,hc,hcf⟩ := exists_le_setAverage hA0 hAfin (hf.mono_set (s := A) sdiff_subset)
  refine ⟨c,hc.1,?_,?_⟩
  · intro i hi
    have hbad : c ∉ Icc ((α i).re-2*η) ((α i).re+2*η) := by
      intro hh
      exact hc.2 (mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨hi,hh⟩⟩)
    by_contra! h
    have hh := abs_le.1 h
    exact hbad ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have hmon : ∫ x in A, f x ≤ ∫ x in window, f x :=
    setIntegral_mono_set hf hf0 (Filter.Eventually.of_forall fun _ hx => hx.1)
  rw [setAverage_eq,smul_eq_mul,← div_eq_inv_mul] at hcf
  refine hcf.trans ((div_le_iff₀ hApos).2 ?_)
  have hp := mul_le_mul_of_nonneg_left hvol (show 0 ≤ (7/4)*M by positivity)
  linarith

/-- The exact mesh from a natural subdivision count. Both endpoints are vertices. -/
noncomputable def abscissa (N i : ℕ) : ℝ := 1/4+(i : ℝ)/(8*(N : ℝ))

theorem abscissa_mem {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) :
    abscissa N i ∈ window := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hr : (i : ℝ) ≤ N := by exact_mod_cast hi
  have hi' : (i : ℝ)/(8*(N : ℝ)) ≤ 1/8 := (div_le_iff₀ (by positivity)).2 (by linarith)
  unfold window abscissa
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩

private theorem exists_abscissa_floor {N : ℕ} (hN : 0 < N) {c : ℝ} (hc : c ∈ window) :
    ∃ i ≤ N, |c-abscissa N i| ≤ 1/(8*(N : ℝ)) := by
  let b := 8*(N : ℝ)
  let x := (c-1/4)*b
  have hb : 0 < b := by dsimp [b]; positivity
  have hx0 : 0 ≤ x := mul_nonneg (sub_nonneg.2 hc.1) hb.le
  have hxN : x ≤ (N : ℝ) := by
    have hbN := mul_le_mul_of_nonneg_right (show c-1/4 ≤ 1/8 by linarith [hc.2]) hb.le
    dsimp [x,b] at *
    linarith
  let i := ⌊x⌋₊
  refine ⟨i,Nat.floor_le_of_le hxN,?_⟩
  have hlo : (i : ℝ) ≤ x := Nat.floor_le hx0
  have hhi : x ≤ (i : ℝ)+1 := (Nat.lt_floor_add_one x).le
  have left : abscissa N i ≤ c := by
    have h := (div_le_iff₀ hb).2 hlo
    dsimp [abscissa,b]
    linarith
  have right : c-abscissa N i ≤ 1/b := by
    have h := (le_div_iff₀ hb).2 hhi
    rw [add_div] at h
    dsimp [abscissa,b] at *
    linarith
  rw [abs_of_nonneg (sub_nonneg.2 left)]
  exact right

/-- Rounded original abscissa, retaining the exact Lipschitz rounding allowance. -/
theorem low_cost_abscissa_with_error {ι : Type*} (s : Finset ι) (α : ι → ℂ) (f : ℝ → ℝ) {M C : ℝ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hf : IntegrableOn f window)
    (hf0 : 0 ≤ᵐ[(volume : Measure ℝ).restrict window] f) (hmean : 8*(∫ c in window, f c) ≤ M)
    (hlip : ∀ x ∈ window, ∀ y ∈ window, |f x-f y| ≤ C*|x-y|)
    {N : ℕ} (hN : 0 < N) (hsep : 1/(8*(N : ℝ)) ≤ safetyRadius s.card) :
    ∃ i ≤ N, (∀ j ∈ s, safetyRadius s.card < |abscissa N i-(α j).re|) ∧
      f (abscissa N i) ≤ (7/4)*M+C*(1/(8*(N : ℝ))) := by
  obtain ⟨c,hc,hsep₀,hf₀⟩ := separated_low_cost s α f hM hf hf0 hmean
  obtain ⟨i,hi,hround⟩ := exists_abscissa_floor hN hc
  have hiwin : abscissa N i ∈ window := abscissa_mem hN hi
  refine ⟨i,hi,?_,?_⟩
  · intro j hj
    have ht : |c-(α j).re| ≤ |c-abscissa N i|+|abscissa N i-(α j).re| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (c-abscissa N i) (abscissa N i-(α j).re)
    linarith [hsep₀ j hj]
  · have hl := (hlip (abscissa N i) hiwin c hc).trans
      (mul_le_mul_of_nonneg_left (by simpa only [abs_sub_comm (abscissa N i) c] using hround) hC)
    linarith [(le_abs_self (f (abscissa N i)-f c)).trans hl]

/-- The retained abscissa rounds to a member of the original rational interval,
with the root-distance and cost slack paid by separate mesh inequalities. -/
theorem low_cost_abscissa {ι : Type*} (s : Finset ι) (α : ι → ℂ) (f : ℝ → ℝ) {M C : ℝ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hf : IntegrableOn f window)
    (hf0 : 0 ≤ᵐ[(volume : Measure ℝ).restrict window] f) (hmean : 8*(∫ c in window, f c) ≤ M)
    (hlip : ∀ x ∈ window, ∀ y ∈ window, |f x-f y| ≤ C*|x-y|)
    {N : ℕ} (hN : 0 < N) (hsep : 1/(8*(N : ℝ)) ≤ safetyRadius s.card)
    (hpay : C*(1/(8*(N : ℝ))) ≤ M/4) :
    ∃ i ≤ N, (∀ j ∈ s, safetyRadius s.card < |abscissa N i-(α j).re|) ∧
      f (abscissa N i) ≤ 2*M := by
  obtain ⟨i,hi,hs,hf'⟩ := low_cost_abscissa_with_error s α f hM hC hf hf0 hmean hlip hN hsep
  exact ⟨i,hi,hs,by linarith⟩

private theorem truncatedPole_horizontal_change (a : ℂ) {η : ℝ} (hη : 0 < η) (c d t : ℝ) :
    |truncatedPole a η ⟨c,t⟩ - truncatedPole a η ⟨d,t⟩| ≤ |c-d|/η^2 := by
  let z : ℂ := ⟨c,t⟩
  let w : ℂ := ⟨d,t⟩
  let x := max ‖z-a‖ η
  let y := max ‖w-a‖ η
  have hx : 0 < x := hη.trans_le (le_max_right _ _)
  have hy : 0 < y := hη.trans_le (le_max_right _ _)
  have hz : z-w = ((c-d : ℝ) : ℂ) := by apply Complex.ext <;> simp [z,w]
  have hxy : |x-y| ≤ |c-d| := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have h := abs_norm_sub_norm_le (z-a) (w-a)
    have eq : (z-a)-(w-a) = z-w := by abel
    simpa only [eq,hz,Complex.norm_real,Real.norm_eq_abs] using h
  have hden : η^2 ≤ x*y := by
    rw [pow_two]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) hη.le hx.le
  have hinv : x⁻¹-y⁻¹ = (y-x)/(x*y) := by field_simp
  change |x⁻¹-y⁻¹| ≤ _
  rw [hinv,abs_div,abs_of_pos (mul_pos hx hy),abs_sub_comm y x]
  exact (div_le_div_of_nonneg_right hxy (mul_nonneg hx.le hy.le)).trans
    (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hη _) hden)

/-- Integrated cost from a single unit bin at the given real abscissa. -/
noncomputable def binCost {ι : Type*} (roots : Finset ι) (α : ι → ℂ) (u d η c : ℝ) : ℝ :=
  ∫ t in u..(u+1), leftMajorant roots α d η ⟨c,t⟩

private theorem binCost_change {ι : Type*} (roots : Finset ι) (α : ι → ℂ) (u d : ℝ) {η : ℝ}
    (hη : 0 < η) (c e : ℝ) :
    |binCost roots α u d η c-binCost roots α u d η e| ≤ ((roots.card : ℝ)/η^2)*|c-e| := by
  have hc (x : ℝ) : IntervalIntegrable (fun t : ℝ => leftMajorant roots α d η ⟨x,t⟩)
      (volume : Measure ℝ) u (u+1) := by
    apply Continuous.intervalIntegrable
    have h (i : ι) : Continuous (fun t : ℝ => truncatedPole (α i) η ⟨x,t⟩) := by
      unfold truncatedPole
      have ht : Continuous (fun t : ℝ => (⟨x,t⟩ : ℂ)) := by
        have eq (t : ℝ) : (⟨x,t⟩ : ℂ) = (x : ℂ)+(t : ℂ)*Complex.I := by
          apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
        simp_rw [eq]
        fun_prop
      exact (((ht.sub continuous_const).norm).max continuous_const).inv₀
        (fun t => (hη.trans_le (le_max_right _ _)).ne')
    exact continuous_const.add (continuous_finsetSum roots fun i _ => h i)
  rw [binCost,binCost,← intervalIntegral.integral_sub (hc c) (hc e), ← Real.norm_eq_abs]
  have hbound (t : ℝ) :
      ‖leftMajorant roots α d η ⟨c,t⟩ - leftMajorant roots α d η ⟨e,t⟩‖ ≤
        (roots.card : ℝ)/η^2*|c-e| := by
    simp only [leftMajorant,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ roots, ‖truncatedPole (α i) η ⟨c,t⟩ - truncatedPole (α i) η ⟨e,t⟩‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _i ∈ roots, |c-e|/η^2 := Finset.sum_le_sum fun i _ => by
        rw [Real.norm_eq_abs]
        exact truncatedPole_horizontal_change (α i) hη c e t
      _ = _ := by simp [nsmul_eq_mul]; ring
  simpa only [add_sub_cancel_left,abs_one,mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := u+1) fun t _ => hbound t

/-- Weighted sum of the original unit-bin costs. A bin index includes its sign
through the supplied lower ordinate. -/
noncomputable def weightedCost {ι β : Type*} (bins : Finset β) (roots : β → Finset ι)
    (α : ι → ℂ) (bottom weight charge : β → ℝ) (η c : ℝ) : ℝ :=
  ∑ j ∈ bins, weight j * binCost (roots j) α (bottom j) (charge j) η c

/-- Left-side finite selection for the averaged contour costs.
The finite list of all roots includes every possible pole on the chosen line. -/
theorem select_weighted_abscissa {ι β : Type*} (allRoots : Finset ι) (bins : Finset β)
    (roots : β → Finset ι) (α : ι → ℂ) (bottom weight charge : β → ℝ)
    (hw : ∀ j ∈ bins, 0 ≤ weight j) (hd : ∀ j ∈ bins, 1 ≤ charge j)
    (hn : ∀ j ∈ bins, ((roots j).card : ℝ) ≤ 45*charge j)
    {N : ℕ} (hN : 0 < N)
    (hsep : 1/(8*(N : ℝ)) ≤ safetyRadius allRoots.card)
    (hpay : (∑ j ∈ bins, weight j * ((roots j).card : ℝ)/(safetyRadius allRoots.card)^2)
      * (1/(8*(N : ℝ))) ≤ (1400*(∑ j ∈ bins, weight j*charge j))/4) :
    ∃ i ≤ N, (∀ j ∈ allRoots, safetyRadius allRoots.card < |abscissa N i-(α j).re|) ∧
      weightedCost bins roots α bottom weight charge (safetyRadius allRoots.card) (abscissa N i) ≤
        2800*(∑ j ∈ bins, weight j*charge j) := by
  let η := safetyRadius allRoots.card
  let f := weightedCost bins roots α bottom weight charge η
  let M := 1400*(∑ j ∈ bins, weight j*charge j)
  let C := ∑ j ∈ bins, weight j*((roots j).card : ℝ)/η^2
  have hη : 0 < η := safetyRadius_pos allRoots.card
  have hM : 0 ≤ M := mul_nonneg (by norm_num) (Finset.sum_nonneg fun i hi =>
    mul_nonneg (hw i hi) (by linarith [hd i hi]))
  have hC : 0 ≤ C := Finset.sum_nonneg fun i hi =>
    div_nonneg (mul_nonneg (hw i hi) (by positivity)) (sq_nonneg η)
  have hcost (j : β) (c e : ℝ) :
      |binCost (roots j) α (bottom j) (charge j) η c -
        binCost (roots j) α (bottom j) (charge j) η e| ≤ ((roots j).card : ℝ)/η^2 * |c-e| :=
    binCost_change (roots j) α (bottom j) (charge j) hη c e
  have hcont (j : β) : Continuous (binCost (roots j) α (bottom j) (charge j) η) := by
    let K : ℝ≥0 := ⟨((roots j).card : ℝ)/η^2,by positivity⟩
    have hl : LipschitzWith K (binCost (roots j) α (bottom j) (charge j) η) :=
      lipschitzWith_iff_dist_le_mul.2 (fun c e => by
        rw [Real.dist_eq,Real.dist_eq]
        exact hcost j c e)
    exact hl.continuous
  have hwin : IsCompact window := isCompact_Icc
  have hi (j : β) : IntegrableOn (fun c => weight j*binCost (roots j) α (bottom j) (charge j) η c) window :=
    ((continuous_const.mul (hcont j)).continuousOn.integrableOn_compact hwin)
  have hf : IntegrableOn f window := integrable_finsetSum bins (fun j _ => hi j)
  have hf0 : 0 ≤ᵐ[(volume : Measure ℝ).restrict window] f := Filter.Eventually.of_forall fun c =>
    Finset.sum_nonneg fun j hj => mul_nonneg (hw j hj) <|
      intervalIntegral.integral_nonneg (by linarith) fun t _ => add_nonneg
        (by linarith [hd j hj]) (Finset.sum_nonneg fun i _ => truncatedPole_nonneg (α i) η ⟨c,t⟩)
  have hmean : 8*(∫ c in window, f c) ≤ M := by
    change 8*(∫ c in window, ∑ j ∈ bins, weight j*binCost (roots j) α (bottom j) (charge j) η c) ≤ _
    rw [integral_finsetSum bins (fun j _ => hi j), Finset.mul_sum]
    change _ ≤ 1400*(∑ j ∈ bins, weight j*charge j)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [integral_const_mul]
    have h := left_majorant_mean (roots j) α (bottom j) (hd j hj) hη (hn j hj)
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc] at h
    change 8*(∫ c in window, binCost (roots j) α (bottom j) (charge j) η c) ≤ 1400*charge j at h
    nlinarith [mul_le_mul_of_nonneg_left h (hw j hj)]
  have hlip : ∀ x ∈ window, ∀ y ∈ window, |f x-f y| ≤ C*|x-y| := by
    intro x _ y _
    change |(∑ j ∈ bins, weight j*binCost (roots j) α (bottom j) (charge j) η x) -
      (∑ j ∈ bins, weight j*binCost (roots j) α (bottom j) (charge j) η y)| ≤ _
    have hCW : C*|x-y| = ∑ j ∈ bins, (weight j*((roots j).card : ℝ)/η^2)*|x-y| := Finset.sum_mul ..
    rw [← Finset.sum_sub_distrib, ← Real.norm_eq_abs,hCW]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw j hj)]
    exact (mul_le_mul_of_nonneg_left (hcost j x y) (hw j hj)).trans_eq (by ring)
  obtain ⟨i,hi,hs,hc⟩ := low_cost_abscissa allRoots α f hM hC hf hf0 hmean hlip hN hsep hpay
  exact ⟨i,hi,hs,hc.trans_eq (by dsimp [M]; ring)⟩

/-- Integer mesh count with a step no larger than the original rational
mesh budget. The additional factor eight comes from the width of the window. -/
def meshDivisions (n J Y : ℕ) : ℕ :=
  (1024*(n+1))^2 * (10000*(J+2)*(Y+1)^2*(n+1))

theorem abscissa_eq_nat_ratio {N : ℕ} (hN : 0 < N) (i : ℕ) :
    abscissa N i = ((2*N+i : ℕ) : ℝ)/(8*(N : ℝ)) := by
  have hN₀ : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold abscissa
  push_cast
  field_simp
  ring

/-- Discharge the numerical separation and rounding budgets by the original
mesh parameters and the common root list. -/
theorem select_computed_weighted_abscissa {ι β : Type*} (allRoots : Finset ι) (bins : Finset β)
    (roots : β → Finset ι) (α : ι → ℂ) (bottom weight charge : β → ℝ)
    (hw : ∀ j ∈ bins, 0 ≤ weight j) (hd : ∀ j ∈ bins, 1 ≤ charge j)
    (hn : ∀ j ∈ bins, ((roots j).card : ℝ) ≤ 45*charge j)
    (hsub : ∀ j ∈ bins, roots j ⊆ allRoots) (J Y : ℕ) :
    let N := meshDivisions allRoots.card J Y
    ∃ i ≤ N, (∀ j ∈ allRoots, safetyRadius allRoots.card < |abscissa N i-(α j).re|) ∧
      weightedCost bins roots α bottom weight charge (safetyRadius allRoots.card) (abscissa N i) ≤
        2800*(∑ j ∈ bins, weight j*charge j) := by
  dsimp only
  let n := allRoots.card
  let k := 1024*(n+1)
  let B := 10000*(J+2)*(Y+1)^2*(n+1)
  let N := meshDivisions n J Y
  let η := safetyRadius n
  have hN : 0 < N := by unfold N meshDivisions; positivity
  have hk : (1 : ℝ) ≤ k := by
    dsimp [k]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hBk : n+1 ≤ B := Nat.le_mul_of_pos_left _ (by positivity)
  have hb1 : (1 : ℝ) ≤ B := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n)).trans hBk
  have hB0 : (0 : ℝ) < B := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hNk : (N : ℝ) = (k : ℝ)^2*(B : ℝ) := by simp [N,meshDivisions,k,B]
  have hηk : η = ((k : ℕ) : ℝ)⁻¹ := by simp [η,safetyRadius,k]
  have hstep : 1/(8*(N : ℝ)) = η^2/(8*(B : ℝ)) := by
    rw [hNk,hηk]
    field_simp
  have hsep : 1/(8*(N : ℝ)) ≤ η := by
    rw [hstep,hηk]
    apply (div_le_iff₀ (by positivity)).2
    have hki : 0 < (k : ℝ)⁻¹ := inv_pos.mpr hk0
    have hki' : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk
    have hsq : ((k : ℝ)⁻¹)^2 ≤ (k : ℝ)⁻¹*1 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left hki' hki.le
    exact hsq.trans (mul_le_mul_of_nonneg_left (by linarith) hki.le)
  apply select_weighted_abscissa allRoots bins roots α bottom weight charge hw hd hn hN hsep
  change (∑ j ∈ bins, weight j*((roots j).card : ℝ)/η^2) * (1/(8*(N : ℝ))) ≤ _
  rw [Finset.sum_mul,hstep]
  calc
    _ ≤ ∑ j ∈ bins, (weight j)/8 := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hcard : ((roots j).card : ℝ) ≤ B := by
        exact_mod_cast (Finset.card_le_card (hsub j hj)).trans ((Nat.le_succ n).trans hBk)
      have hratio : ((roots j).card : ℝ)/(8*(B : ℝ)) ≤ 1/8 :=
        (div_le_iff₀ (by positivity)).2 (by linarith)
      have hη0 : 0 < η := safetyRadius_pos n
      calc
        _ = weight j * (((roots j).card : ℝ)/(8*(B : ℝ))) := by field_simp
        _ ≤ _ := by simpa only [mul_one_div,mul_one] using mul_le_mul_of_nonneg_left hratio (hw j hj)
    _ ≤ _ := by
      have hM : ((1400*(∑ j ∈ bins, weight j*charge j))/4 : ℝ) =
          ∑ j ∈ bins, 350*(weight j*charge j) := by
        calc
          _ = 350*(∑ j ∈ bins, weight j*charge j) := by ring
          _ = _ := Finset.mul_sum ..
      rw [hM]
      apply Finset.sum_le_sum
      intro j hj
      nlinarith [mul_le_mul_of_nonneg_left (hd j hj) (hw j hj),hw j hj]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedLeftMesh
