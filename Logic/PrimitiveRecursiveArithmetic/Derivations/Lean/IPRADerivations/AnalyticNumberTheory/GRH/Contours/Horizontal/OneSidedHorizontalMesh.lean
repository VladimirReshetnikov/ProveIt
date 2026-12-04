import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.OneSidedHorizontalMean
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.OneSidedLeftMesh

/-!
# One rational height for the two horizontal sides

Affinely map the unit interval of heights onto the left-side mesh window.
The mesh's exclusion step treats each root twice, once for each sign.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedHorizontalMesh

open MeasureTheory Set OneSidedPoleAverage OneSidedHorizontalMean OneSidedLeftMesh
open scoped Interval BigOperators NNReal

private theorem continuous_horizontal_line (t : ℝ) :
    Continuous (fun x : ℝ => (⟨x,t⟩ : ℂ)) :=
  Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)

theorem truncatedPole_vertical_change (a : ℂ) {η : ℝ} (hη : 0 < η) (x t u : ℝ) :
    |truncatedPole a η ⟨x,t⟩ - truncatedPole a η ⟨x,u⟩| ≤ |t-u|/η^2 := by
  let z : ℂ := ⟨x,t⟩
  let w : ℂ := ⟨x,u⟩
  let b := max ‖z-a‖ η
  let c := max ‖w-a‖ η
  have hb : 0 < b := hη.trans_le (le_max_right _ _)
  have hc : 0 < c := hη.trans_le (le_max_right _ _)
  have hz : z-w = ((t-u : ℝ) : ℂ)*Complex.I := by
    apply Complex.ext <;> simp [z,w,Complex.mul_re,Complex.mul_im]
  have hbc : |b-c| ≤ |t-u| := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have h := abs_norm_sub_norm_le (z-a) (w-a)
    have eq : (z-a)-(w-a) = z-w := by abel
    simpa only [eq,hz,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] using h
  have hden : η^2 ≤ b*c := by
    rw [pow_two]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) hη.le hb.le
  have hinv : b⁻¹-c⁻¹ = (c-b)/(b*c) := by field_simp
  change |b⁻¹-c⁻¹| ≤ _
  rw [hinv,abs_div,abs_of_pos (mul_pos hb hc),abs_sub_comm c b]
  exact (div_le_div_of_nonneg_right hbc (mul_nonneg hb.le hc.le)).trans
    (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hη _) hden)

theorem horizontalCost_change {ι : Type*} (roots : Finset ι) (α : ι → ℂ) (d : ℝ) {η : ℝ}
    (hη : 0 < η) (t u : ℝ) :
    |horizontalCost roots α d η t-horizontalCost roots α d η u| ≤
      ((7/4)*(roots.card : ℝ)/η^2)*|t-u| := by
  have hc (s : ℝ) : IntervalIntegrable (fun x : ℝ => leftMajorant roots α d η ⟨x,s⟩)
      (volume : Measure ℝ) (1/4) 2 :=
    ((continuous_majorant roots α d hη).comp (continuous_horizontal_line s)).intervalIntegrable _ _
  rw [horizontalCost,horizontalCost,← intervalIntegral.integral_sub (hc t) (hc u), ← Real.norm_eq_abs]
  have hbound (x : ℝ) :
      ‖leftMajorant roots α d η ⟨x,t⟩ - leftMajorant roots α d η ⟨x,u⟩‖ ≤
        (roots.card : ℝ)/η^2*|t-u| := by
    simp only [leftMajorant,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ roots, ‖truncatedPole (α i) η ⟨x,t⟩ - truncatedPole (α i) η ⟨x,u⟩‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _i ∈ roots, |t-u|/η^2 := Finset.sum_le_sum fun i _ => by
        rw [Real.norm_eq_abs]
        exact truncatedPole_vertical_change (α i) hη x t u
      _ = _ := by simp [nsmul_eq_mul]; ring
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (1/4 : ℝ)) (b := 2) fun x _ => hbound x).trans_eq ?_
  norm_num
  ring

theorem continuous_horizontalCost {ι : Type*} (roots : Finset ι) (α : ι → ℂ)
    (d : ℝ) {η : ℝ} (hη : 0 < η) : Continuous (horizontalCost roots α d η) := by
  let K : ℝ≥0 := ⟨(7/4)*(roots.card : ℝ)/η^2,by positivity⟩
  apply (show LipschitzWith K (horizontalCost roots α d η) from ?_).continuous
  exact lipschitzWith_iff_dist_le_mul.2 (fun x y => by
    rw [Real.dist_eq,Real.dist_eq]
    exact horizontalCost_change roots α d hη x y)

/-- The unit-window mesh needs only this many subdivisions for the
two horizontal costs. -/
def horizontalDivisions (n : ℕ) : ℕ := 1024^2*(n+1)^3

/-- Height of a point of the unit-window mesh. -/
noncomputable def height (u : ℝ) (N i : ℕ) : ℝ := u+(i : ℝ)/(N : ℝ)

theorem height_mem (u : ℝ) {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) :
    height u N i ∈ Icc u (u+1) := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hi' : (i : ℝ) ≤ N := by exact_mod_cast hi
  unfold height
  exact ⟨le_add_of_nonneg_right (by positivity), add_le_add_right
    ((div_le_one hN').2 hi') u⟩

theorem height_eq_nat_ratio (u : ℕ) {N : ℕ} (hN : 0 < N) (i : ℕ) :
    height u N i = ((u*N+i : ℕ) : ℝ)/(N : ℝ) := by
  have hN₀ : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold height
  push_cast
  field_simp

/-- The original horizontal selector retains the explicit rounding
allowance, leaving a reserve below the published budget. -/
theorem select_horizontal_height_with_slack {ι : Type*} (all top bottom : Finset ι) (α : ι → ℂ)
    (u : ℝ) {d : ℝ} (hd : 1 ≤ d) (hTop : top ⊆ all) (hBottom : bottom ⊆ all)
    (hTopCount : (top.card : ℝ) ≤ 45*d) (hBottomCount : (bottom.card : ℝ) ≤ 45*d) :
    let η := safetyRadius all.card
    let N := horizontalDivisions all.card
    ∃ i ≤ N, let T := height u N i
      T ∈ Icc u (u+1) ∧
      (∀ j ∈ all, η < |T-(α j).im| ∧ η < |-T-(α j).im|) ∧
      horizontalCost top α d η T + horizontalCost bottom α d η (-T) ≤ 6304*d := by
  dsimp only
  let n := all.card
  let η := safetyRadius n
  let N := horizontalDivisions n
  let A := horizontalCost top α d η
  let B := horizontalCost bottom α d η
  let F := fun t : ℝ => A t+B (-t)
  let shift := u-2
  let f := fun c : ℝ => F (8*c+shift)
  let S := (Finset.univ : Finset Bool) ×ˢ all
  let g := fun p : Bool × ι => if p.1 then (α p.2).im else -(α p.2).im
  let β := fun p : Bool × ι => (⟨(g p-shift)/8,0⟩ : ℂ)
  let C := 28*(n : ℝ)/η^2
  have hη : 0 < η := safetyRadius_pos n
  have hN : 0 < N := by unfold N horizontalDivisions; positivity
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hcard : S.card = 2*n := by simp [S,n]
  have hA := continuous_horizontalCost top α d hη
  have hB := continuous_horizontalCost bottom α d hη
  have hF : Continuous F := hA.add (hB.comp continuous_neg)
  have hfa : Continuous f := hF.comp ((continuous_const.mul continuous_id).add continuous_const)
  have hfi : IntegrableOn f window := hfa.continuousOn.integrableOn_compact isCompact_Icc
  have hf0 : 0 ≤ᵐ[(volume : Measure ℝ).restrict window] f := Filter.Eventually.of_forall fun _ =>
    add_nonneg (horizontalCost_nonneg top α (by linarith) _) (horizontalCost_nonneg bottom α (by linarith) _)
  have hmean : 8*(∫ c in window, f c) ≤ 3600*d := by
    have hmA := horizontal_mean top α u hd hη hTopCount
    have hmB := horizontal_mean bottom α (-u-1) hd hη hBottomCount
    have hb : (∫ t : ℝ in u..(u+1), B (-t)) = ∫ t : ℝ in (-u-1)..(-u), B t := by
      simpa only [neg_add,sub_eq_add_neg] using intervalIntegral.integral_comp_neg B (a := u) (b := u+1)
    have hm : (∫ t : ℝ in u..(u+1), F t) ≤ 3600*d := by
      have hAi : IntervalIntegrable A volume u (u+1) := hA.intervalIntegrable _ _
      have hBi : IntervalIntegrable (fun t => B (-t)) volume u (u+1) :=
        (hB.comp continuous_neg).intervalIntegrable _ _
      change (∫ t : ℝ in u..(u+1), A t+B (-t)) ≤ _
      rw [intervalIntegral.integral_add hAi hBi,hb]
      rw [show -u-1+1 = -u by ring] at hmB
      exact (add_le_add hmA.le hmB.le).trans_eq (by ring)
    have hchange := intervalIntegral.integral_comp_mul_add
      (a := (1/4 : ℝ)) (b := 3/8) F (c := 8) (by norm_num) shift
    change (∫ c : ℝ in (1/4)..(3/8), f c) = _ at hchange
    have ha : 8*(1/4 : ℝ)+shift = u := by dsimp [shift]; ring
    have hb' : 8*(3/8 : ℝ)+shift = u+1 := by dsimp [shift]; ring
    rw [ha,hb'] at hchange
    rw [window,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num),hchange]
    simpa using hm
  have hlip : ∀ x ∈ window, ∀ y ∈ window, |f x-f y| ≤ C*|x-y| := by
    intro x _ y _
    let t := 8*x+shift
    let u' := 8*y+shift
    have hTop' : (top.card : ℝ) ≤ n := by exact_mod_cast Finset.card_le_card hTop
    have hBottom' : (bottom.card : ℝ) ≤ n := by exact_mod_cast Finset.card_le_card hBottom
    have hA' := horizontalCost_change top α d hη t u'
    have hB' := horizontalCost_change bottom α d hη (-t) (-u')
    rw [show -t - -u' = -(t-u') by ring,abs_neg] at hB'
    have h := (abs_add_le (A t-A u') (B (-t)-B (-u'))).trans (add_le_add hA' hB')
    have heq : f x-f y = (A t-A u')+(B (-t)-B (-u')) := by
      dsimp [f,F,t,u']; ring
    have ht : |t-u'| = 8*|x-y| := by
      rw [show t-u' = 8*(x-y) by dsimp [t,u']; ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)]
    rw [heq]
    refine h.trans ?_
    rw [ht]
    have hab := mul_le_mul_of_nonneg_right (add_le_add hTop' hBottom')
      (show 0 ≤ 14*|x-y|/η^2 by positivity)
    calc
      _ = ((top.card : ℝ)+(bottom.card : ℝ))*(14*|x-y|/η^2) := by ring
      _ ≤ _ := hab.trans_eq (by dsimp [C]; ring)
  have hsep : 1/(8*(N : ℝ)) ≤ safetyRadius S.card := by
    have hn₀ : 0 ≤ (n : ℝ) := by positivity
    rw [hcard,safetyRadius,← one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    simp [N,horizontalDivisions]
    have hsq := sq_nonneg (n : ℝ)
    have hcb : 0 ≤ (n : ℝ)^3 := pow_nonneg hn₀ _
    nlinarith only [hn₀,hsq,hcb]
  have hpay : C*(1/(8*(N : ℝ))) ≤ 7/2 := by
    have hsmall : C*(1/(8*(N : ℝ))) = 7*(n : ℝ)/(2*((n : ℝ)+1)) := by
      dsimp [C,η,safetyRadius,N,horizontalDivisions]
      push_cast
      field_simp
      ring
    rw [hsmall]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  obtain ⟨i,hi,hs,hf⟩ :=
    low_cost_abscissa_with_error S β f (show 0 ≤ 3600*d by linarith) (show 0 ≤ C by dsimp [C]; positivity)
      hfi hf0 hmean hlip hN hsep
  have hr : 8*abscissa N i+shift = height u N i := by
    dsimp [abscissa,height,shift]
    field_simp
    ring
  refine ⟨i,hi,height_mem u hN hi,?_,?_⟩
  · have hη' : η ≤ 8*safetyRadius S.card := by
      rw [hcard]
      dsimp [η,safetyRadius]
      rw [← one_div,← one_div,← mul_div_assoc, mul_one]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdist (p : Bool × ι) (hp : p ∈ S) : η < |height u N i-g p| := by
      have h := hη'.trans_lt (mul_lt_mul_of_pos_left (hs p hp) (by norm_num : (0:ℝ)<8))
      have he : height u N i-g p = 8*(abscissa N i-(β p).re) := by
        rw [← hr]
        dsimp [β]
        ring
      rwa [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)]
    intro j hj
    refine ⟨?_,?_⟩
    · simpa [g] using hdist (true,j) (by simp [S,hj])
    · have hf' := hdist (false,j) (by simp [S,hj])
      change η < |height u N i-(-(α j).im)| at hf'
      rw [show height u N i-(-(α j).im) = -(-height u N i-(α j).im) by ring,abs_neg] at hf'
      exact hf'
  · change F (height u N i) ≤ 6304*d
    rw [← hr]
    change f (abscissa N i) ≤ _
    linarith

/-- A common rational mesh height for the two horizontal end strips, with
clearance from every root on both sides and the total cost below (8000d). -/
theorem select_horizontal_height {ι : Type*} (all top bottom : Finset ι) (α : ι → ℂ)
    (u : ℝ) {d : ℝ} (hd : 1 ≤ d) (hTop : top ⊆ all) (hBottom : bottom ⊆ all)
    (hTopCount : (top.card : ℝ) ≤ 45*d) (hBottomCount : (bottom.card : ℝ) ≤ 45*d) :
    let η := safetyRadius all.card
    let N := horizontalDivisions all.card
    ∃ i ≤ N, let T := height u N i
      T ∈ Icc u (u+1) ∧
      (∀ j ∈ all, η < |T-(α j).im| ∧ η < |-T-(α j).im|) ∧
      horizontalCost top α d η T + horizontalCost bottom α d η (-T) ≤ 7200*d := by
  obtain ⟨i,hi,hT,hsep,hc⟩ :=
    select_horizontal_height_with_slack all top bottom α u hd hTop hBottom hTopCount hBottomCount
  exact ⟨i,hi,hT,hsep,hc.trans (by linarith)⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedHorizontalMesh
