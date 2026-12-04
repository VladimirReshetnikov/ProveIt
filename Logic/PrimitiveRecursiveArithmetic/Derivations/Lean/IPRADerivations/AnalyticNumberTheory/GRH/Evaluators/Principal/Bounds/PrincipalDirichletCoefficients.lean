import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.QuarticDirichletCoefficients

/-!
# Exact coefficient conversion for principal regularization

The principal Dirichlet head converges absolutely near the report anchor.
Multiplication by `s - 1` has just the integer diagonal coefficient
`anchor - 1` and one shift in the centered Taylor coefficients.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalDirichletCoefficients

open Complex DirichletCharacter Filter Metric Set
open QuarticTaylorApproximation (anchor anchor_ge outerRadius)
open QuarticDirichletCoefficients (finitePrefix prefixCoefficient prefix_contDiff
  prefix_iteratedDeriv_div coefficient_eq_iteratedDeriv_div)
open FiniteCauchyApproximation (coefficient)
open scoped BigOperators

private theorem norm_term_le_re_ge_two {q : ℕ} (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 2 ≤ z.re) {n : ℕ} (hn : 0 < n) :
    ‖LSeries.term (χ ·) z n‖ ≤ 1/(n : ℝ)^2 := by
  rw [LSeries.norm_term_eq,if_neg hn.ne']
  have hp : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow := Real.rpow_le_rpow_of_exponent_le hp hz
  norm_num only [Real.rpow_two] at hpow
  exact (div_le_div_of_nonneg_right (χ.norm_le_one _) (by positivity)).trans
    (div_le_div_of_nonneg_left zero_le_one (by positivity) hpow)

private theorem sum_inv_diff (N M : ℕ) :
    (∑ i ∈ Finset.range M, (1/((N : ℝ)+i)-1/((N : ℝ)+i+1))) =
      1/(N : ℝ)-1/((N : ℝ)+M) := by
  induction M with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ,ih,Nat.cast_succ]; ring

/-- Absolute convergence at real part at least two pays an elementary tail. -/
theorem norm_head_sub_lFunction_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (N : ℕ) (hN : 0 < N) {z : ℂ} (hz : 2 ≤ z.re) :
    ‖χ.LFunction z-finitePrefix (χ ·) N z‖ ≤ 1/(N : ℝ) := by
  let T := LSeries.term (χ ·) z
  have htail (M : ℕ) : ‖finitePrefix (χ ·) (N+M) z-finitePrefix (χ ·) N z‖ ≤ 1/(N : ℝ) := by
    have he : finitePrefix (χ ·) (N+M) z-finitePrefix (χ ·) N z =
        ∑ i ∈ Finset.range M, T (N+i+1) := by
      unfold finitePrefix
      rw [Finset.sum_range_add]
      simp [T,_root_.add_comm N]
    rw [he]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ Finset.range M, (1/((N : ℝ)+i)-1/((N : ℝ)+i+1)) := by
        refine Finset.sum_le_sum fun i _ => (norm_term_le_re_ge_two χ hz (by omega)).trans ?_
        push_cast
        let x : ℝ := (N : ℝ)+i
        have hx : 0 < x := by unfold x; positivity
        change 1/(x+1)^2 ≤ 1/x-1/(x+1)
        rw [div_sub_div _ _ hx.ne' (by positivity : x+1 ≠ 0)]
        have hcomp : x*(x+1) ≤ (x+1)^2 := by nlinarith
        simpa using div_le_div_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1) (by positivity) hcomp
      _ ≤ _ := by
        rw [sum_inv_diff]
        exact sub_le_self _ (by positivity)
  have hz' : 1 < z.re := (by norm_num : (1 : ℝ) < 2).trans_le hz
  have ht₀ := (χ.LSeriesSummable_of_one_lt_re hz').hasSum.tendsto_sum_nat
  have ht : Tendsto (fun M : ℕ => finitePrefix (χ ·) M z) atTop (nhds (χ.LFunction z)) := by
    rw [χ.LFunction_eq_LSeries hz', LSeries]
    convert ht₀.comp (tendsto_add_atTop_nat 1) using 1
    funext M
    change (∑ i ∈ Finset.range M, T (i+1)) = ∑ i ∈ Finset.range (M+1), T i
    rw [Finset.sum_range_succ']
    simp [T]
  have hl := ((ht.comp (tendsto_add_atTop_nat N)).sub_const (finitePrefix (χ ·) N z)).norm
  exact le_of_tendsto hl (Eventually.of_forall (fun M => by simpa [_root_.add_comm M N] using htail M))

/-- The regularized finite head computed from the principal coefficients. -/
noncomputable def head (q N : ℕ) (z : ℂ) : ℂ :=
  (z-1)*finitePrefix ((1 : DirichletCharacter ℂ q) ·) N z

/-- Centered coefficients of this head, including the zeroth coefficient. -/
noncomputable def headCoefficient (q a N : ℕ) : ℕ → ℂ
  | 0 => ((a : ℂ)-1)*prefixCoefficient ((1 : DirichletCharacter ℂ q) ·) a N 0
  | j+1 => ((a : ℂ)-1)*prefixCoefficient ((1 : DirichletCharacter ℂ q) ·) a N (j+1)+
      prefixCoefficient ((1 : DirichletCharacter ℂ q) ·) a N j

private theorem head_contDiff (q N : ℕ) : ContDiff ℂ ⊤ (head q N) :=
  (contDiff_id.sub contDiff_const).mul (prefix_contDiff _ _)

private theorem iteratedDeriv_affine_mul (f : ℂ → ℂ) (hf : ContDiff ℂ ⊤ f) (j : ℕ) (z : ℂ) :
    iteratedDeriv (j+1) (fun x : ℂ => (x-1)*f x) z =
      (z-1)*iteratedDeriv (j+1) f z+(j+1 : ℂ)*iteratedDeriv j f z := by
  have hder (k : ℕ) (z : ℂ) : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f z) z := by
    rw [iteratedDeriv_succ]
    exact ((hf.differentiable_iteratedDeriv k (by simp)) z).hasDerivAt
  induction j generalizing z with
  | zero =>
    have ha := (hasDerivAt_id z).sub_const (1 : ℂ)
    rw [iteratedDeriv_succ,iteratedDeriv_zero]
    exact ((ha.mul (hder 0 z)).deriv).trans (by simp [iteratedDeriv_zero,iteratedDeriv_succ,_root_.add_comm])
  | succ j ih =>
    have ha := (hasDerivAt_id z).sub_const (1 : ℂ)
    have he : iteratedDeriv (j+1) (fun x : ℂ => (x-1)*f x) =
        (fun x : ℂ => (x-1)*iteratedDeriv (j+1) f x+(j+1 : ℂ)*iteratedDeriv j f x) :=
      funext ih
    rw [iteratedDeriv_succ,he]
    refine ((ha.mul (hder (j+1) z)).add ((hder j z).const_mul (j+1 : ℂ))).deriv.trans ?_
    simp only [id,Nat.cast_succ]
    ring

/-- The regularization shift is exact at every coefficient order. -/
theorem coefficient_head_eq (q a N j : ℕ) {R : ℝ} (hR : 0 < R) :
    coefficient (head q N) (a : ℂ) R j = headCoefficient q a N j := by
  let f := finitePrefix ((1 : DirichletCharacter ℂ q) ·) N
  rw [coefficient_eq_iteratedDeriv_div ((head_contDiff q N).differentiable (by simp)) _ hR]
  cases j with
  | zero =>
    rw [headCoefficient,← prefix_iteratedDeriv_div,iteratedDeriv_zero,iteratedDeriv_zero]
    simp [head]
  | succ j =>
    change iteratedDeriv (j+1) (fun x : ℂ => (x-1)*f x) (a : ℂ)/(j+1).factorial = _
    rw [iteratedDeriv_affine_mul f (prefix_contDiff _ _),headCoefficient,← prefix_iteratedDeriv_div,
      ← prefix_iteratedDeriv_div,Nat.factorial_succ]
    push_cast
    field_simp
    rfl

/-- The tail for the regularized Taylor coefficients uses only the
radius-one circle at the original integer anchor. -/
theorem coefficient_error (q J N j : ℕ) [NeZero q] (hN : 0 < N) :
    ‖coefficient (LFunctionTrivChar₁ q) (anchor J : ℂ) (outerRadius J) j-
      headCoefficient q (anchor J) N j‖ ≤ ((anchor J : ℝ)+2)/(N : ℝ) := by
  let F := LFunctionTrivChar₁ q
  let G := head q N
  let a := (anchor J : ℂ)
  let B := ((anchor J : ℝ)+2)/(N : ℝ)
  have ha := anchor_ge J
  have hR : 0 < outerRadius J := by unfold outerRadius; linarith only [ha]
  have hF := differentiable_LFunctionTrivChar₁ q
  have hG := (head_contDiff q N).differentiable (by simp)
  have he : ∀ w ∈ sphere a 1, ‖F w-G w‖ ≤ B := by
    intro w hw
    have hdist : ‖w-a‖ = 1 := by simpa only [mem_sphere,dist_eq_norm] using hw
    have hr := Complex.abs_re_le_norm (w-a)
    rw [hdist,Complex.sub_re,show a.re = (anchor J : ℝ) from Complex.natCast_re _] at hr
    have hw₂ : 2 ≤ w.re := by linarith only [ha,(abs_le.1 hr).1]
    have hw₁ : w ≠ 1 := by intro h; rw [h,one_re] at hw₂; norm_num at hw₂
    have hnorm : ‖w‖ ≤ (anchor J : ℝ)+1 := by
      exact (norm_le_norm_sub_add w a).trans_eq (by rw [hdist,show ‖a‖ = (anchor J : ℝ) from Complex.norm_natCast _,_root_.add_comm])
    have hn : ‖w-1‖ ≤ (anchor J : ℝ)+2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith only [hnorm])
    dsimp only [F,G,B,head]
    rw [LFunctionTrivChar₁,Function.update_of_ne hw₁,← mul_sub,norm_mul,← mul_one_div]
    exact mul_le_mul hn (norm_head_sub_lFunction_le (1 : DirichletCharacter ℂ q) N hN hw₂)
      (norm_nonneg _) (by positivity)
  have htail := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j zero_lt_one
    (hF.sub hG).diffContOnCl he
  change _ ≤ B
  rw [iteratedDeriv_sub hF.contDiff.contDiffAt hG.contDiff.contDiffAt,one_pow,div_one] at htail
  rw [← coefficient_head_eq q (anchor J) N j hR,coefficient_eq_iteratedDeriv_div hF _ hR,
    coefficient_eq_iteratedDeriv_div hG _ hR,← sub_div,norm_div]
  rw [show ‖(j.factorial : ℂ)‖ = (j.factorial : ℝ) by simp]
  exact (div_le_iff₀ (by positivity)).2 (htail.trans_eq (_root_.mul_comm _ _))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalDirichletCoefficients
