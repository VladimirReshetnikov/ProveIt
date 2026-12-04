import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightGridFormula
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorContour

/-!
# Standard-model existence of principal mesh certificates

On a fixed closed report box, nonvanishing supplies a positive
minimum. A sufficiently small mesh tolerance then yields a passing
finite rational certificate for the actual principal coefficient program.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightGridCompleteness

open_ipra
open Complex DirichletCharacter Metric Set Polynomial
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (naturalTerms)
open StandardGaussianFiniteFolds (eval_numeral)
open ComplexQuarticBoxCover (InBox left)
open PrincipalApproximantBounds (derivativeCap)
open PrincipalRightBoxGrid (denominator meshBase first vertex)
open PrincipalRightRationalGrid (GridCertified principal_box_margin samplingPrecision sampling_payment vertexGuard)
open PrincipalRightGridFormula (vertexGuard_iff)
open PrincipalTaylorComputedApproximation (computedApproximant_error)
open QuarticTaylorApproximation (mem_inner_disk_of_rectangle)
open QuadraticRightBoxGrid (re_box_lower)
open QuarticTaylorContour (cutoff_lt_two)

private theorem mesh_pos (q L H D : ℕ) (hq : 0 < q) (hL : 0 < L) (hD : 0 < D) :
    0 < denominator q L H D := by unfold denominator meshBase derivativeCap; positivity

/-- All active rational vertices are inside that same closed report box. -/
theorem vertex_in_box (q L H D : ℕ) (hq : 0 < q) (hL : 0 < L) (hD : 0 < D)
    {i j : ℕ} (hfirst : first q L H D ≤ i) (hi : i ≤ 4*denominator q L H D)
    (hj : j ≤ 2*H*denominator q L H D) : InBox L H (vertex (denominator q L H D) H i j) := by
  let S := denominator q L H D
  have hS : 0 < (S : ℝ) := Nat.cast_pos.2 (mesh_pos q L H D hq hL hD)
  have hleft : (S : ℝ)*left L = (first q L H D : ℝ) := by
    unfold S denominator first left
    push_cast
    have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp
    ring
  have hfirst' : (first q L H D : ℝ) ≤ i := by exact_mod_cast hfirst
  have hi' : (i : ℝ) ≤ 4*(S : ℝ) := by exact_mod_cast hi
  have hj' : (j : ℝ) ≤ 2*(H : ℝ)*(S : ℝ) := by exact_mod_cast hj
  refine ⟨?_,?_,abs_le.2 ⟨?_,?_⟩⟩
  · change left L ≤ (i : ℝ)/S
    apply (le_div_iff₀ hS).2
    rwa [_root_.mul_comm, hleft]
  · change (i : ℝ)/S ≤ 4
    exact (div_le_iff₀ hS).2 hi'
  · change -(H : ℝ) ≤ (j : ℝ)/S-H
    linarith only [show 0 ≤ (j : ℝ)/S by positivity]
  · change (j : ℝ)/S-(H : ℝ) ≤ H
    have h := (div_le_iff₀ hS).2 hj'
    linarith only [h]

/-- An explicit uniform margin pays every literal principal vertex check
at the given rational resolution. -/
theorem gridCertified_of_margin (q J L H D : ℕ) [NeZero q] (hL : 0 < L) (hD : 0 < D)
    (hHJ : H ≤ J+8) (hmargin : ∀ z, InBox L H z → 2/(D : ℝ) ≤ ‖LFunctionTrivChar₁ q z‖) :
    GridCertified q J L H D := by
  let S := denominator q L H D
  let k := samplingPrecision D
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hS : 0 < S := mesh_pos q L H D hq hL hD
  change ∀ i : Fin (4*S+1), ∀ j : Fin (2*H*S+1), first q L H D ≤ i.val → _
  intro i j hi
  have hw := vertex_in_box q L H D hq hL hD hi (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
  let w := vertex S H i.val j.val
  have hheight : |w.im| ≤ (J : ℝ)+8 := hw.2.2.trans (by exact_mod_cast hHJ)
  have he := (computedApproximant_error q J k (mem_inner_disk_of_rectangle J (re_box_lower hw)
    hw.2.1 hheight)).trans (sampling_payment D hD)
  have hm := hmargin w hw
  have hn := norm_sub_norm_le (LFunctionTrivChar₁ q w)
    ((PrincipalTaylorComputedApproximation.computedApproximant q J k).eval w)
  rw [norm_sub_rev] at hn
  have hpay : 1/(D : ℝ) ≤ ‖(PrincipalTaylorComputedApproximation.computedApproximant q J k).eval w‖ := by
    have h' : (0 : ℝ) ≤ 1/(D : ℝ) := by positivity
    have hscale : (2 : ℝ)/D - 1/(4*(D : ℝ)) ≥ 1/(D : ℝ) := by
      rw [show (2 : ℝ)/D - 1/(4*(D : ℝ)) = (7/4)*(1/(D : ℝ)) by ring]
      linarith only [h']
    linarith only [hscale,he,hm,hn]
  let e : Fin 0 → ℕ := Fin.elim0
  apply (vertexGuard_iff (num q) (num J) (num k) (num D) (num S) (num H) (num i.val) (num j.val) e
    (by rwa [eval_numeral]) (by rwa [eval_numeral])).2
  simpa only [eval_numeral] using hpay

/-- A nonvanishing continuous function on a fixed box has a rational denominator of margin. -/
theorem exists_resolution_of_zero_free (L H : ℕ) (hL : 0 < L) (F : ℂ → ℂ) (hF : Continuous F)
    (h : ∀ z, InBox L H z → F z ≠ 0) :
    ∃ D : ℕ, 0 < D ∧ ∀ z, InBox L H z → 2/(D : ℝ) ≤ ‖F z‖ := by
  let U := {z : ℂ | InBox L H z}
  have hU : IsCompact U := by
    have he : U = Icc (left L) 4 ×ℂ Icc (-(H : ℝ)) H := by
      ext z
      simp only [U,mem_setOf_eq,mem_reProdIm,mem_Icc,InBox,abs_le]
      tauto
    rw [he]
    exact isCompact_Icc.reProdIm isCompact_Icc
  have hne : U.Nonempty := by
    refine ⟨(2 : ℂ), ?_⟩
    change InBox L H (2 : ℂ)
    refine ⟨(cutoff_lt_two L hL).le,by norm_num,?_⟩
    simp [Nat.cast_nonneg]
  obtain ⟨z,hz,hm⟩ := hU.exists_isMinOn hne
    hF.norm.continuousOn
  have hz' : InBox L H z := hz
  let μ := ‖F z‖
  have hμ : 0 < μ := norm_pos_iff.2 (h z hz')
  obtain ⟨D,hD⟩ := exists_nat_gt (2/μ)
  have hD' : (0 : ℝ) < D := (by positivity : 0 < 2/μ).trans hD
  refine ⟨D,Nat.cast_pos.1 hD',?_⟩
  intro v hv
  have hmul : 2 < (D : ℝ)*μ := (div_lt_iff₀ hμ).1 hD
  have hp : 2/(D : ℝ) ≤ μ := ((div_lt_iff₀ hD').2 (by rwa [_root_.mul_comm])).le
  exact hp.trans (hm hv)

/-- On a fixed closed box the standard-model certificate exists exactly
when the actual regularized principal function is nonvanishing. -/
theorem exists_gridCertified_iff_zero_free (q J L H : ℕ) [NeZero q] (hL : 0 < L) (hHJ : H ≤ J+8) :
    (∃ D : ℕ, 0 < D ∧ GridCertified q J L H D) ↔
      ∀ z, InBox L H z → LFunctionTrivChar₁ q z ≠ 0 := by
  constructor
  · rintro ⟨D,hD,hc⟩ z hz he
    have h := principal_box_margin q J L H D hL hD hHJ hc hz
    rw [he,norm_zero] at h
    have hD' : 0 < (D : ℝ) := Nat.cast_pos.2 hD
    exact (not_le_of_gt (by positivity : (0 : ℝ) < 1/(2*(D : ℝ)))) h
  · intro h
    obtain ⟨D,hD,hm⟩ := exists_resolution_of_zero_free L H hL (LFunctionTrivChar₁ q)
      (differentiable_LFunctionTrivChar₁ q).continuous h
    exact ⟨D,hD,gridCertified_of_margin q J L H D hL hD hHJ hm⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalRightGridCompleteness
