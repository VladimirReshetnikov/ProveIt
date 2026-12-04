import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.GaussianTaylorGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Polynomials.SplitPolynomialPerturbation

/-!
# Explicit root magnitude bound for a rounded Taylor polynomial

A nonzero Gaussian-rational coefficient on a common denominator grid pays
at least one mesh unit. Working in the centered variable keeps the Cauchy
root bound in terms of the original Taylor coefficient list.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianGridRootBudget

open OneSidedSplitPolynomial GaussianTaylorGrid FiniteCauchyApproximation SplitPolynomialPerturbation Polynomial
open scoped BigOperators

/-- Every nonzero grid point has modulus at least one mesh unit. -/
theorem point_norm_ge_mesh (D : ℕ) (hD : 0 < D) (u v : ℤ) (h : point D u v ≠ 0) :
    1/(D : ℝ) ≤ ‖point D u v‖ := by
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have habs (n : ℤ) (hn : n ≠ 0) : 1/(D : ℝ) ≤ |(n : ℝ)/(D : ℝ)| := by
    rw [abs_div, abs_of_pos hD']
    exact div_le_div_of_nonneg_right (by exact_mod_cast Int.one_le_abs hn) hD'.le
  by_cases hu : u = 0
  · have hv : v ≠ 0 := by
      intro hv
      apply h
      rw [hu,hv]
      apply Complex.ext <;> simp [point]
    exact (habs _ hv).trans (Complex.abs_im_le_norm (point D u v))
  · exact (habs _ hu).trans (Complex.abs_re_le_norm (point D u v))

/-- The coefficients in the centered variable are the original list,
with zero coefficients beyond its length. -/
theorem coeff_shifted_zero (co : ℕ → ℂ) (N j : ℕ) :
    (shifted co 0 N).coeff j = if j < N then co j else 0 := by
  simp [shifted, finsetSum_coeff, Finset.sum_ite_eq]

/-- A nonzero rounded polynomial has all its roots strictly within the
explicit radius `D*M+3` in the centered variable. -/
theorem cauchyBound_rounded (co : ℕ → ℂ) (N D : ℕ) (hD : 0 < D) {M : ℝ}
    (hM : 0 ≤ M) (hco : ∀ j < N, ‖co j‖ ≤ M)
    (hP : shifted (snap D ∘ co) 0 N ≠ 0) :
    ((shifted (snap D ∘ co) 0 N).cauchyBound : ℝ) ≤ D*M+3 := by
  let P := shifted (snap D ∘ co) 0 N
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hlead : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
  have hlt : P.natDegree < N := by
    by_contra! hge
    apply hlead
    rw [leadingCoeff, coeff_shifted_zero, if_neg hge.not_gt]
  have hlead' : 1/(D : ℝ) ≤ ‖P.leadingCoeff‖ := by
    unfold P at hlead ⊢
    rw [leadingCoeff, coeff_shifted_zero, if_pos hlt] at hlead ⊢
    exact point_norm_ge_mesh D hD _ _ hlead
  have hcoef (j : ℕ) (hj : j < P.natDegree) : ‖P.coeff j‖ ≤ M + 2 / D := by
    have hjN := hj.trans hlt
    unfold P
    rw [coeff_shifted_zero, if_pos hjN, Function.comp_apply]
    have h := norm_le_norm_sub_add (snap D (co j)) (co j)
    linarith [norm_snap_sub_le D hD (co j), hco j hjN]
  calc
    (P.cauchyBound : ℝ) ≤ (D : ℝ)*(M+2/D)+1 :=
      cauchyBound_le_of_coefficient_bounds P hD' (by positivity) hlead' hcoef
    _ = D*M+3 := by field_simp; ring

/-- Common denominator for returning all the perturbed roots on one grid. -/
def rootDenominator (N D M S k : ℕ) : ℕ :=
  2^(k+1)*(M+2)*(N+1)*(1+S+(D*M+3))^N

/-- Changing the expansion center translates the input of the same
centered coefficient list. -/
theorem eval_shifted_eq_eval_centered (co : ℕ → ℂ) (c z : ℂ) (N : ℕ) :
    (shifted co c N).eval z = (shifted co 0 N).eval (z-c) := by
  rw [eval_shifted, eval_shifted]
  simp

private theorem abs_floor_mul_le (D B : ℕ) (x : ℝ) (hx : |x| ≤ B) :
    |⌊(D : ℝ)*x⌋| ≤ (D*B : ℕ) := by
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hlow := mul_le_mul_of_nonneg_left (abs_le.1 hx).1 hD
  have hhigh := mul_le_mul_of_nonneg_left (abs_le.1 hx).2 hD
  have hhigh' : (↑⌊(D : ℝ)*x⌋ : ℝ) ≤ (D*B : ℕ) := by
    push_cast
    exact (Int.floor_le _).trans hhigh
  exact abs_le.2 ⟨Int.le_floor.2 (by push_cast; linarith), by exact_mod_cast hhigh'⟩

/-- Round all the exact complex roots on one explicit grid. The rounded
polynomial uses the same (Gaussian-rational) leading coefficient and no
more factors than the size of the Taylor list. -/
theorem exists_rounded_taylor_split (co : ℕ → ℂ) (c : ℂ) (N D M S k : ℕ)
    (hD : 0 < D) (hco : ∀ j < N, ‖co j‖ ≤ M)
    (hP : shifted (snap D ∘ co) 0 N ≠ 0) :
    let E := rootDenominator N D M S k
    let R := D*M+3
    ∃ n : ℕ, ∃ u v : Fin n → ℤ, ∃ u₀ v₀ : ℤ, n ≤ N ∧
      (∀ i, |u i| ≤ (E*R : ℕ) ∧ |v i| ≤ (E*R : ℕ)) ∧
      |u₀| ≤ (D*M : ℕ) ∧ |v₀| ≤ (D*M : ℕ) ∧
      ∀ z, ‖z-c‖ ≤ (S : ℝ) →
        ‖(splitPolynomial Finset.univ (fun i => c+point E (u i) (v i)) (point D u₀ v₀)).eval z -
          (shifted (snap D ∘ co) c N).eval z‖ ≤ 1/(2 : ℝ)^k := by
  let P := shifted (snap D ∘ co) 0 N
  let R := D*M+3
  let E := rootDenominator N D M S k
  have hE : 0 < E := by unfold E rootDenominator; positivity
  have hE' : 0 < (E : ℝ) := by exact_mod_cast hE
  have hEnorm : (2 : ℝ) ≤ E := by
    have hM₂ : (1 : ℝ) ≤ ↑M + 2 := by linarith [Nat.cast_nonneg (α := ℝ) M]
    have hU₁ : (1 : ℝ) ≤ 1 + ↑S + (↑D * ↑M + 3) := by
      linarith [Nat.cast_nonneg (α := ℝ) S, show (0 : ℝ) ≤ (↑D * ↑M + 3) by positivity]
    have hN₁ : (1 : ℝ) ≤ ↑N + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    unfold E rootDenominator
    push_cast
    rw [pow_succ]
    calc
      (2 : ℝ) = 1*2*1*1*1 := by norm_num
      _ ≤ 2^k*2*(↑M+2)*(↑N+1)*(1+↑S+(↑D*↑M+3))^N := by
        gcongr <;> first | assumption | exact one_le_pow₀ hU₁ | exact one_le_pow₀ (by norm_num)
  have hε : 0 ≤ (2 : ℝ)/E := by positivity
  have hε₁ : (2 : ℝ)/E ≤ 1 := (div_le_iff₀ hE').2 (by simpa using hEnorm)
  have hR : (P.cauchyBound : ℝ) ≤ ↑R := by
    push_cast [R]
    exact cauchyBound_rounded co N D hD (Nat.cast_nonneg _) hco hP
  obtain ⟨n, roots, hn, hroots, hsplit⟩ :=
    exists_shifted_indexed_split_of_root_approximation P hP c (snap E)
      (Nat.cast_nonneg (α := ℝ) S) hR hε hε₁ (fun x _ => norm_snap_sub_le E hE x)
  have hdeg : n ≤ N := hn.trans_le (shifted_degree_le _ _ _)
  have hlt : P.natDegree < N := by
    by_contra! hge
    apply hP
    apply leadingCoeff_eq_zero.mp
    change P.leadingCoeff = 0
    unfold P
    rw [leadingCoeff, coeff_shifted_zero, if_neg hge.not_gt]
  have hlead : P.leadingCoeff = snap D (co P.natDegree) := by
    unfold P
    rw [leadingCoeff, coeff_shifted_zero, if_pos hlt]
    rfl
  have hleadNorm : ‖P.leadingCoeff‖ ≤ (M : ℝ)+2 := by
    rw [hlead]
    have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have hδ : (2 : ℝ)/D ≤ 2 := (div_le_iff₀ (zero_lt_one.trans_le hD')).2 (by linarith)
    linarith [norm_le_norm_sub_add (snap D (co P.natDegree)) (co P.natDegree),
      norm_snap_sub_le D hD (co P.natDegree), hco _ hlt]
  refine ⟨n, fun i => ⌊(E : ℝ)*(roots i).re⌋, fun i => ⌊(E : ℝ)*(roots i).im⌋,
    ⌊(D : ℝ)*(co P.natDegree).re⌋, ⌊(D : ℝ)*(co P.natDegree).im⌋, hdeg,
    (fun i => ⟨abs_floor_mul_le E R _ ((Complex.abs_re_le_norm _).trans (hroots i)),
      abs_floor_mul_le E R _ ((Complex.abs_im_le_norm _).trans (hroots i))⟩),
    abs_floor_mul_le D M _ ((Complex.abs_re_le_norm _).trans (hco _ hlt)),
    abs_floor_mul_le D M _ ((Complex.abs_im_le_norm _).trans (hco _ hlt)), ?_⟩
  intro z hz
  rw [eval_shifted_eq_eval_centered]
  change ‖(splitPolynomial Finset.univ (fun i => c+snap E (roots i))
    (snap D (co P.natDegree))).eval z - P.eval (z-c)‖ ≤ _
  rw [← hlead]
  have hU' : (1 : ℝ) ≤ 1+↑S+↑R := by
    linarith [Nat.cast_nonneg (α := ℝ) S, Nat.cast_nonneg (α := ℝ) R]
  refine (hsplit z hz).trans ?_
  calc
    _ ≤ (↑M+2)*((↑N+1)*(2/↑E)*(1+↑S+↑R)^N) := by
      gcongr
      · exact (Nat.cast_le.2 hdeg).trans (by linarith)
    _ = 1/(2 : ℝ)^k := by
      simp only [E, rootDenominator, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one, pow_succ, R]
      have hU'' : (1+↑S+(↑D*↑M+3) : ℝ) ≠ 0 := by positivity
      field_simp

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianGridRootBudget
