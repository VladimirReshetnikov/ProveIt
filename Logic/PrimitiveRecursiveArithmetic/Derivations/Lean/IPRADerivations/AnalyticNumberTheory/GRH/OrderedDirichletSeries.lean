import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.LSeries.ZMod
import Mathlib.Data.Nat.Sqrt

/-!
# Ordered Dirichlet series on the positive half-plane

Abel summation converts bounded coefficient prefixes into an absolutely
and locally uniformly convergent series on `0 < re s`. Its value agrees
with the continued L-function whenever the coefficients are periodic and
have zero sum over one period.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrderedDirichletSeries

open Complex Filter Finset MeasureTheory Set Topology

private noncomputable def weight (n : ℕ) (s : ℂ) : ℂ :=
  ((n : ℝ) + 1 : ℝ) ^ (-s)

private noncomputable def coeffSum (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ range n, f (i + 1)

private noncomputable def abelTerm (f : ℕ → ℂ) (n : ℕ) (s : ℂ) : ℂ :=
  coeffSum f (n + 1) * (weight n s - weight (n + 1) s)

private noncomputable def value (f : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑' n, abelTerm f n s

private theorem prefix_succ (f : ℕ → ℂ) (n : ℕ) :
    coeffSum f (n + 1) = coeffSum f n + f (n + 1) :=
  sum_range_succ _ _

private theorem term_eq_weight (f : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    LSeries.term f s (n + 1) = f (n + 1) * weight n s := by
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero _), div_eq_mul_inv, weight, cpow_neg]
  push_cast
  rfl

private theorem finite_abel (f : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    (∑ i ∈ range n, LSeries.term f s (i + 1)) =
      (∑ i ∈ range n, abelTerm f i s) + coeffSum f n * weight n s := by
  induction n with
  | zero => simp [coeffSum]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih, term_eq_weight, abelTerm, prefix_succ]
    ring

private theorem norm_weight_sub_le (n : ℕ) {s : ℂ} {δ B : ℝ}
    (hδ : 0 < δ) (hs : δ ≤ s.re) (hB : ‖s‖ ≤ B) :
    ‖weight n s - weight (n + 1) s‖ ≤ B * ((n : ℝ) + 1) ^ (-δ - 1) := by
  let a : ℝ := (n : ℝ) + 1
  have ha : 1 ≤ a := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hpos : 0 < s.re := hδ.trans_le hs
  have hderiv (x : ℝ) (hx : x ∈ Icc a (a + 1)) :
      HasDerivWithinAt (fun y : ℝ => (y : ℂ)^(-s)) (-s * (x : ℂ)^(-s-1))
        (Icc a (a + 1)) x :=
    (hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le (ha.trans hx.1)).ne')
      (neg_ne_zero.mpr (ne_zero_of_re_pos hpos))).hasDerivWithinAt
  have hbound (x : ℝ) (hx : x ∈ Ico a (a + 1)) :
      ‖-s * (x : ℂ)^(-s-1)‖ ≤ B * a ^ (-δ - 1) := by
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le (ha.trans hx.1)),
      sub_re, neg_re, one_re]
    refine mul_le_mul hB ?_ (Real.rpow_nonneg (zero_le_one.trans (ha.trans hx.1)) _)
      ((norm_nonneg s).trans hB)
    exact (Real.rpow_le_rpow_of_exponent_le (ha.trans hx.1) (by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le ha) hx.1 (by linarith))
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound (a + 1)
    (right_mem_Icc.2 (by linarith))
  rw [show a + 1 - a = 1 by ring, mul_one, norm_sub_rev] at h
  simpa only [a, weight, Nat.cast_add, Nat.cast_one] using h

private theorem abel_majorant_summable (C B : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun n : ℕ => (C * B) * ((n : ℝ) + 1) ^ (-δ - 1)) := by
  have h := (Real.summable_nat_rpow.mpr (show -δ - 1 < -1 by linarith)).mul_left (C * B)
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

private theorem norm_abel_le {f : ℕ → ℂ} {C B δ : ℝ} (hC : ∀ n, ‖coeffSum f n‖ ≤ C)
    (hδ : 0 < δ) (n : ℕ) {s : ℂ} (hs : δ ≤ s.re) (hB : ‖s‖ ≤ B) :
    ‖abelTerm f n s‖ ≤ (C * B) * ((n : ℝ) + 1) ^ (-δ - 1) := by
  rw [abelTerm, norm_mul, mul_assoc]
  exact mul_le_mul (hC _) (norm_weight_sub_le n hδ hs hB) (norm_nonneg _)
    ((norm_nonneg _).trans (hC 0))

private theorem differentiable_value {f : ℕ → ℂ} {C : ℝ} (hC : ∀ n, ‖coeffSum f n‖ ≤ C) :
    DifferentiableOn ℂ (value f) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  let δ : ℝ := s.re / 2
  let B : ℝ := ‖s‖ + 1
  let U : Set ℂ := {z | δ < z.re} ∩ {z | ‖z‖ < B}
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hsU : s ∈ U := ⟨by change δ < s.re; dsimp [δ]; linarith,
    by change ‖s‖ < B; dsimp [B]; linarith⟩
  have hweight (n : ℕ) : Differentiable ℂ (weight n) := by
    have hz : ((↑((n : ℝ) + 1) : ℂ)) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    exact differentiable_id.neg.const_cpow (Or.inl hz)
  have hd := differentiableOn_tsum_of_summable_norm (abel_majorant_summable C B hδ)
    (fun n => ((differentiable_const (coeffSum f (n + 1)) : Differentiable ℂ (fun _ : ℂ => coeffSum f (n + 1))).mul
      ((hweight n).sub (hweight (n + 1)))).differentiableOn)
    hU (fun n z hz => norm_abel_le hC hδ n hz.1.le hz.2.le)
  exact (hd.differentiableAt (hU.mem_nhds hsU)).differentiableWithinAt

private theorem tendsto_prefix {f : ℕ → ℂ} {C : ℝ} (hC : ∀ n, ‖coeffSum f n‖ ≤ C)
    {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun n => ∑ i ∈ range n, LSeries.term f s (i + 1)) atTop (𝓝 (value f s)) := by
  have hsum : Summable (fun n => abelTerm f n s) :=
    Summable.of_norm_bounded (abel_majorant_summable C ‖s‖ hs)
      (fun n => norm_abel_le hC hs n le_rfl le_rfl)
  have hweight : Tendsto (fun n : ℕ => ((n : ℝ) + 1)^(-s.re)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hs).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hboundary : Tendsto (fun n => coeffSum f n * weight n s) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (g := fun n : ℕ => C * ((n : ℝ) + 1)^(-s.re))
        (fun _ => norm_nonneg _) (fun n => ?_) ?_)
    · rw [norm_mul, weight, norm_cpow_eq_rpow_re_of_pos (by positivity), neg_re]
      exact mul_le_mul_of_nonneg_right (hC n) (Real.rpow_nonneg (by positivity) _)
    · simpa only [mul_zero] using hweight.const_mul C
  have h := hsum.hasSum.tendsto_sum_nat.add hboundary
  rw [add_zero] at h
  exact h.congr (fun n => (finite_abel f s n).symm)

private def residueEquiv (q : ℕ) [NeZero q] : Fin q ≃ ZMod q where
  toFun i := i.val
  invFun x := ⟨x.val, x.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv := ZMod.natCast_zmod_val

/-- The ordered coefficient sum through one full set of residues. -/
theorem sum_range_natCast_eq_sum {q : ℕ} [NeZero q] (Φ : ZMod q → ℂ) :
    ∑ n ∈ range q, Φ n = ∑ x : ZMod q, Φ x :=
  (Fin.sum_univ_eq_sum_range (fun n => Φ n) q).symm.trans ((residueEquiv q).sum_comp Φ)

private theorem coeffSum_period {q : ℕ} [NeZero q] (Φ : ZMod q → ℂ)
    (hΦ : ∑ x : ZMod q, Φ x = 0) : coeffSum (Φ ·) q = 0 := by
  have h := sum_range_natCast_eq_sum Φ
  have heq := sum_range_succ' (fun i : ℕ => Φ i) q
  rw [sum_range_succ, Nat.cast_zero] at heq
  change (∑ i ∈ range q, Φ i) + Φ q = coeffSum (Φ ·) q + Φ 0 at heq
  rw [ZMod.natCast_self, h, hΦ, zero_add] at heq
  exact add_right_cancel (heq.symm.trans (zero_add (Φ 0)).symm)

private theorem coeffSum_add_period {q : ℕ} [NeZero q] (Φ : ZMod q → ℂ)
    (hΦ : ∑ x : ZMod q, Φ x = 0) (k : ℕ) : coeffSum (Φ ·) (q + k) = coeffSum (Φ ·) k := by
  change (∑ i ∈ range (q + k), Φ ((i + 1 : ℕ) : ZMod q)) = _
  rw [sum_range_add]
  change coeffSum (Φ ·) q + (∑ i ∈ range k, Φ ((q + i + 1 : ℕ) : ZMod q)) = _
  rw [coeffSum_period Φ hΦ, zero_add, coeffSum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_add]

private theorem coeffSum_norm_le {q : ℕ} [NeZero q] (Φ : ZMod q → ℂ) (B : ℝ)
    (hΦ : ∑ x : ZMod q, Φ x = 0) (hB : ∀ x, ‖Φ x‖ ≤ B) (n : ℕ) :
    ‖coeffSum (Φ ·) n‖ ≤ q * B := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hq : q ≤ n
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hq
      rw [coeffSum_add_period Φ hΦ]
      exact ih _ (by have := Nat.pos_of_ne_zero (NeZero.ne q); omega)
    · calc
        ‖coeffSum (Φ ·) n‖ ≤ ∑ i ∈ range n, ‖Φ ((i + 1 : ℕ) : ZMod q)‖ := norm_sum_le _ _
        _ ≤ (n : ℝ) * B := by simpa using sum_le_sum (s := range n) (fun i _ => hB (i + 1 : ℕ))
        _ ≤ (q : ℝ) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast (not_le.mp hq).le)
          ((norm_nonneg _).trans (hB 0))

/-- For a periodic mean-zero coefficient function, ordinary ordered Dirichlet prefixes
converge to its named L-function on the open positive half-plane. -/
theorem tendsto_LFunction {q : ℕ} [NeZero q] (Φ : ZMod q → ℂ) (B : ℝ)
    (hΦ : ∑ x : ZMod q, Φ x = 0) (hB : ∀ x, ‖Φ x‖ ≤ B) {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun n => ∑ i ∈ range n, LSeries.term (Φ ·) s (i + 1)) atTop (𝓝 (ZMod.LFunction Φ s)) := by
  have hbound := coeffSum_norm_le Φ B hΦ hB
  have habove {z : ℂ} (hz : 1 < z.re) : value (Φ ·) z = ZMod.LFunction Φ z := by
    refine tendsto_nhds_unique (tendsto_prefix hbound (zero_lt_one.trans hz)) ?_
    rw [ZMod.LFunction_eq_LSeries Φ hz]
    refine ((ZMod.LSeriesSummable_of_one_lt_re Φ hz).hasSum.tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)).congr (fun n => ?_)
    rw [Function.comp_apply, sum_range_succ', LSeries.term_zero, add_zero]
  let H : Set ℂ := {z | 0 < z.re}
  have hH : IsOpen H := isOpen_lt continuous_const continuous_re
  have hA : AnalyticOnNhd ℂ (value (Φ ·)) H := (differentiable_value hbound).analyticOnNhd hH
  have hLd : Differentiable ℂ (ZMod.LFunction Φ) := fun z =>
    ZMod.differentiableAt_LFunction Φ z (Or.inr hΦ)
  have hL : AnalyticOnNhd ℂ (ZMod.LFunction Φ) H := fun z _ => hLd.analyticAt z
  have hEq : value (Φ ·) =ᶠ[𝓝 (2 : ℂ)] ZMod.LFunction Φ := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)] with z hz
    exact habove hz
  have he := hA.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
    (show (2 : ℂ) ∈ H by norm_num [H]) hEq hs
  rw [← he]
  exact tendsto_prefix hbound hs

private theorem coeffSum_zero_of_dvd {q : ℕ} [NeZero q] (Φ : ZMod q → ℂ)
    (hΦ : ∑ x : ZMod q, Φ x = 0) {N : ℕ} (hN : q ∣ N) : coeffSum (Φ ·) N = 0 := by
  obtain ⟨n, rfl⟩ := hN
  induction n with
  | zero => simp [coeffSum]
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm, coeffSum_add_period Φ hΦ, ih]

private theorem finite_abel_period {q : ℕ} [NeZero q] (Φ : ZMod q → ℂ)
    (hΦ : ∑ x : ZMod q, Φ x = 0) (s : ℂ) {N : ℕ} (hN : q ∣ N) :
    (∑ i ∈ range N, LSeries.term (Φ ·) s (i + 1)) = ∑ i ∈ range N, abelTerm (Φ ·) i s := by
  rw [finite_abel, coeffSum_zero_of_dvd Φ hΦ hN, zero_mul, add_zero]

/-- Quantitative finite truncation for mean-zero periodic coefficients at two whole periods. -/
theorem norm_prefix_sub_prefix_le_of_dvd {q : ℕ} [NeZero q] (Φ : ZMod q → ℂ) (C : ℝ)
    (hΦ : ∑ x : ZMod q, Φ x = 0) (hC : ∀ x, ‖Φ x‖ ≤ C) {s : ℂ} {δ B : ℝ}
    (hδ : 0 < δ) (hs : δ ≤ s.re) (hB : ‖s‖ ≤ B) {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M)
    (hNq : q ∣ N) (hMq : q ∣ M) :
    ‖(∑ i ∈ range M, LSeries.term (Φ ·) s (i + 1)) - ∑ i ∈ range N, LSeries.term (Φ ·) s (i + 1)‖ ≤
      ((q : ℝ) * C * B) * ((N : ℝ)^(-δ) / δ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hpow : -δ - 1 < -1 := by linarith
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-δ - 1)) (Icc (N : ℝ) (M : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (hNpos.trans_le hx.1) hxy (by linarith)
  have hint : IntegrableOn (fun x : ℝ => x ^ (-δ - 1)) (Ioi (N : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt hpow hNpos
  have hnonneg (x : ℝ) (hx : x ∈ Ioi (N : ℝ)) : 0 ≤ x ^ (-δ - 1) :=
    Real.rpow_nonneg (hNpos.trans hx).le _
  rw [finite_abel_period Φ hΦ s hMq, finite_abel_period Φ hΦ s hNq, ← sum_Ico_eq_sub _ hNM]
  calc
    _ ≤ ∑ i ∈ Finset.Ico N M, ‖abelTerm (Φ ·) i s‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.Ico N M, ((q : ℝ) * C * B) * ((i : ℝ) + 1)^(-δ - 1) :=
      sum_le_sum fun i _ => norm_abel_le (coeffSum_norm_le Φ C hΦ hC) hδ i hs hB
    _ ≤ ((q : ℝ) * C * B) * (∫ x in Ioi (N : ℝ), x^(-δ - 1)) := by
      rw [← mul_sum]
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
      have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa only [Nat.cast_add, Nat.cast_one] using hanti.sum_Ico_le_integral hint hnonneg
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt hpow hNpos, show -δ - 1 + 1 = -δ by ring, div_neg, neg_div, neg_neg]

/-- Quantitative truncation of the named L-function at a positive multiple of the period. -/
theorem norm_LFunction_sub_prefix_le_of_dvd {q : ℕ} [NeZero q] (Φ : ZMod q → ℂ) (C : ℝ)
    (hΦ : ∑ x : ZMod q, Φ x = 0) (hC : ∀ x, ‖Φ x‖ ≤ C) {s : ℂ} {δ B : ℝ}
    (hδ : 0 < δ) (hs : δ ≤ s.re) (hB : ‖s‖ ≤ B) {N : ℕ} (hN : 0 < N) (hNq : q ∣ N) :
    ‖ZMod.LFunction Φ s - ∑ i ∈ range N, LSeries.term (Φ ·) s (i + 1)‖ ≤
      ((q : ℝ) * C * B) * ((N : ℝ)^(-δ) / δ) := by
  let cutoff (n : ℕ) := N + q * n
  have hcut : Tendsto cutoff atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_id
    have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
    exact (by simpa using Nat.mul_le_mul_right n hq : n ≤ q*n).trans (Nat.le_add_left _ _)
  have hlim := ((tendsto_LFunction Φ C hΦ hC (hδ.trans_le hs)).comp hcut).sub_const
    (∑ i ∈ range N, LSeries.term (Φ ·) s (i + 1))
  refine le_of_tendsto hlim.norm (Eventually.of_forall (fun n => ?_))
  exact norm_prefix_sub_prefix_le_of_dvd Φ C hΦ hC hδ hs hB hN (Nat.le_add_right _ _) hNq
    (dvd_add hNq (dvd_mul_right _ _))

/-- The half-plane `Re s ≥ 1/2` admits one inverse-square-root error budget. -/
theorem norm_LFunction_sub_prefix_le_half {q : ℕ} [NeZero q] (Φ : ZMod q → ℂ)
    (hΦ : ∑ x : ZMod q, Φ x = 0) (hΦb : ∀ x, ‖Φ x‖ ≤ 1) {s : ℂ} {B : ℝ}
    (hs : 1/2 ≤ s.re) (hB : ‖s‖ ≤ B) {N : ℕ} (hN : 0 < N) (hNq : q ∣ N) :
    ‖ZMod.LFunction Φ s - ∑ i ∈ range N, LSeries.term (Φ ·) s (i + 1)‖ ≤
      2 * q * B / Real.sqrt N := by
  have h := norm_LFunction_sub_prefix_le_of_dvd Φ 1 hΦ hΦb (by norm_num : (0 : ℝ) < 1/2)
    hs hB hN hNq
  convert h using 1
  rw [Real.rpow_neg (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow]
  ring

/-- The whole-period bound with the integer square root, so the denominator is rationally computable. -/
theorem norm_LFunction_sub_prefix_le_natSqrt {q : ℕ} [NeZero q] (Φ : ZMod q → ℂ)
    (hΦ : ∑ x : ZMod q, Φ x = 0) (hΦb : ∀ x, ‖Φ x‖ ≤ 1) {s : ℂ} {B : ℝ}
    (hs : 1/2 ≤ s.re) (hB : ‖s‖ ≤ B) {N : ℕ} (hN : 0 < N) (hNq : q ∣ N) :
    ‖ZMod.LFunction Φ s - ∑ i ∈ range N, LSeries.term (Φ ·) s (i + 1)‖ ≤
      2 * q * B / (N.sqrt : ℝ) := by
  have hroot : (N.sqrt : ℝ) ≤ Real.sqrt N :=
    (Real.le_sqrt (by positivity) (by positivity)).2 (by exact_mod_cast Nat.sqrt_le' N)
  have hrootPos : 0 < (N.sqrt : ℝ) := by exact_mod_cast Nat.sqrt_pos.mpr hN
  have hB0 := (norm_nonneg _).trans hB
  exact (norm_LFunction_sub_prefix_le_half Φ hΦ hΦb hs hB hN hNq).trans
    (div_le_div_of_nonneg_left (by positivity) hrootPos hroot)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrderedDirichletSeries
