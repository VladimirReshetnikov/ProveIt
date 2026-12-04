import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourKernelReading

/-! # Finite quadrature on the original rational right-contour window -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourQuadrature

open Set MeasureTheory
open scoped Interval BigOperators

/-- Left-endpoint quadrature with an explicit equal-mesh error. -/
theorem equal_mesh_error (g : ℝ → ℂ) (a δ L : ℝ) (M : ℕ) (hδ : 0 ≤ δ)
    (hg : ContinuousOn g (Icc a (a+(M : ℝ)*δ)))
    (hL : ∀ t ∈ Icc a (a+(M : ℝ)*δ), ∀ u ∈ Icc a (a+(M : ℝ)*δ),
      ‖g t-g u‖ ≤ L*|t-u|)
    (hL₀ : 0 ≤ L) :
    ‖(∫ t in a..a+(M : ℝ)*δ, g t) -
      ∑ i ∈ Finset.range M, (δ : ℂ)*g (a+(i : ℝ)*δ)‖ ≤ (M : ℝ)*L*δ^2 := by
  let node (i : ℕ) := a+(i : ℝ)*δ
  have mono : Monotone node := by
    intro i j hij
    have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    exact _root_.add_le_add_right (mul_le_mul_of_nonneg_right hij' hδ) a
  have step (i : ℕ) : node (i+1)-node i = δ := by simp only [node,Nat.cast_add,Nat.cast_one]; ring
  have start : node 0 = a := by simp [node]
  have sub (i : ℕ) (hi : i < M) : Icc (node i) (node (i+1)) ⊆ Icc a (node M) := by
    rw [← start]
    exact Icc_subset_Icc (mono (Nat.zero_le _)) (mono (Nat.succ_le_of_lt hi))
  have integrable (i : ℕ) (hi : i < M) : IntervalIntegrable g volume (node i) (node (i+1)) :=
    (hg.mono (sub i hi)).intervalIntegrable_of_Icc (mono (Nat.le_succ _))
  have split := intervalIntegral.sum_integral_adjacent_intervals integrable
  rw [start] at split
  change ‖(∫ t in a..node M, g t) - ∑ i ∈ Finset.range M, (δ : ℂ)*g (node i)‖ ≤ _
  rw [← split, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range M, ‖(∫ t in node i..node (i+1), g t) - (δ : ℂ)*g (node i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range M, (L*δ)*δ := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.1 hi
      have hconst : (∫ _t in node i..node (i+1), g (node i)) = (δ : ℂ)*g (node i) := by
        rw [intervalIntegral.integral_const,step,Complex.real_smul]
      rw [← hconst,← intervalIntegral.integral_sub (integrable i hi') (intervalIntegrable_const)]
      have hm := mono (Nat.le_succ i)
      have hn : node i ∈ Icc a (node M) := sub i hi' ⟨le_rfl,hm⟩
      have bound := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := node i) (b := node (i+1)) (C := L*δ) (f := fun t => g t-g (node i)) (by
          intro t ht
          rw [uIoc_of_le hm] at ht
          have hu := hL t (sub i hi' ⟨ht.1.le,ht.2⟩) (node i) hn
          rw [abs_of_nonneg (sub_nonneg.2 ht.1.le)] at hu
          exact hu.trans (mul_le_mul_of_nonneg_left ((sub_le_sub_right ht.2 _).trans_eq (step i)) hL₀))
      rwa [abs_of_nonneg (sub_nonneg.2 hm),step] at bound
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open OneSidedPerronInversion (eulerPoint)
open OneSidedHorizontalError (smoothingKernel)
open RetainedRightContourRootSum (rowWeight)
open RetainedRightContourKernelReading (ordinate row_weight_error)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (eval_numeral)

variable {n : ℕ}

/-- Abscissae of the original restricted mesh, measured in the height variable. -/
noncomputable def windowNode (S U i : ℕ) : ℝ := -(U : ℝ)/S+(i : ℝ)/S

/-- Use the actual kernel weight program at each consecutive row of the window. -/
noncomputable def sampledWindow (p y h S H U : PTm n) (e : Fin n → ℕ) (g : ℝ → ℂ) : ℂ :=
  let s := termValue S e
  let u := termValue U e
  ∑ i ∈ Finset.range (2*u), readGaussian (rowWeight p y h S H (num (s*termValue H e-u+i))) e *
    g (windowNode s u i)

/-- The full mesh ordinate agrees with the window coordinate at its shifted index. -/
theorem ordinate_windowNode (S H U i : ℕ) (hS : 0 < S) (hU : U ≤ S*H) :
    ordinate S H (S*H-U+i) = windowNode S U i := by
  have s₀ : (S : ℝ) ≠ 0 := by positivity
  rw [ordinate,windowNode,Nat.cast_add,Nat.cast_sub hU,Nat.cast_mul]
  field_simp
  ring

/-- On the exact mesh from `−U/S` to `U/S`, compose the analytic left-endpoint
mesh error with the independent error of the actual kernel program. The
amplitude bound is for the factor multiplying the kernel. -/
theorem sampled_window_error (p y h S H U : PTm n) (e : Fin n → ℕ) (g : ℝ → ℂ) (B L : ℝ)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e) (hS : 0 < termValue S e)
    (hU : termValue U e ≤ termValue S e*termValue H e) (hL₀ : 0 ≤ L) :
    let s := termValue S e
    let u := termValue U e
    let T := (u : ℝ)/s
    let Y := termValue y e+termValue h e
    let F := fun t => Complex.I*smoothingKernel (termValue y e) Y (termValue h e) (eulerPoint t)*g t
    ContinuousOn F (Icc (-T) T) →
    (∀ t ∈ Icc (-T) T, ∀ v ∈ Icc (-T) T, ‖F t-F v‖ ≤ L*|t-v|) →
    (∀ t ∈ Icc (-T) T, ‖g t‖ ≤ B) →
    ‖(∫ t in -T..T, F t) - sampledWindow p y h S H U e g‖ ≤
      (2*(u : ℝ))*(L/(s : ℝ)^2+
        B*((Y : ℝ)^3+(termValue y e : ℝ)^3)/
          (6*(termValue h e : ℝ)*s*(2 : ℝ)^(termValue p e))) := by
  let s := termValue S e
  let u := termValue U e
  let T := (u : ℝ)/s
  let Y := termValue y e+termValue h e
  let F := fun t => Complex.I*smoothingKernel (termValue y e) Y (termValue h e) (eulerPoint t)*g t
  let δ : ℝ := 1/s
  let E : ℝ := ((Y : ℝ)^3+(termValue y e : ℝ)^3)/
    (6*(termValue h e : ℝ)*s*(2 : ℝ)^(termValue p e))
  have hδ : 0 ≤ δ := by positivity
  have window_end : -T+((2*u : ℕ) : ℝ)*δ = T := by
    simp only [T,δ,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have mesh (i : ℕ) : -T+(i : ℝ)*δ = windowNode s u i := by
    simp only [windowNode,T,δ]
    ring
  change ContinuousOn F (Icc (-T) T) →
    (∀ t ∈ Icc (-T) T, ∀ v ∈ Icc (-T) T, ‖F t-F v‖ ≤ L*|t-v|) →
    (∀ t ∈ Icc (-T) T, ‖g t‖ ≤ B) →
    ‖(∫ t in -T..T, F t) - sampledWindow p y h S H U e g‖ ≤
      (2*(u : ℝ))*(L/(s : ℝ)^2+
        B*((Y : ℝ)^3+(termValue y e : ℝ)^3)/
          (6*(termValue h e : ℝ)*s*(2 : ℝ)^(termValue p e)))
  intro hc hLip hBound
  have quad := equal_mesh_error F (-T) δ L (2*u) hδ (by rw [window_end]; exact hc)
    (by rw [window_end]; exact hLip) hL₀
  rw [window_end] at quad
  simp_rw [mesh] at quad
  let ideal := ∑ i ∈ Finset.range (2*u), (δ : ℂ)*F (windowNode s u i)
  have phase : ‖ideal - sampledWindow p y h S H U e g‖ ≤ (2*(u : ℝ))*E*B := by
    dsimp only [ideal,sampledWindow,s,u]
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ Finset.range (2*u), ‖(δ : ℂ)*F (windowNode s u i) -
        readGaussian (rowWeight p y h S H (num (s*termValue H e-u+i))) e*g (windowNode s u i)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range (2*u), E*B := by
        apply Finset.sum_le_sum
        intro i hi
        let t := windowNode s u i
        have hnode : t ∈ Icc (-T) T := by
          change windowNode s u i ∈ Icc (-T) T
          rw [← mesh]
          constructor
          · apply le_add_of_nonneg_right
            exact mul_nonneg (by positivity) hδ
          · have hi' : i ≤ 2*u := Nat.le_of_lt (Finset.mem_range.1 hi)
            have hi'' : (i : ℝ) ≤ ((2*u : ℕ) : ℝ) := by exact_mod_cast hi'
            exact (_root_.add_le_add_right (mul_le_mul_of_nonneg_right hi'' hδ) (-T)).trans_eq window_end
        have row := row_weight_error p y h S H (num (s*termValue H e-u+i)) e hy hh hS
        simp only [eval_numeral] at row
        rw [show ordinate (termValue S e) (termValue H e) (s*termValue H e-u+i) = t from
          ordinate_windowNode s (termValue H e) u i hS hU] at row
        change ‖(Complex.I/(s : ℂ))*smoothingKernel (termValue y e) Y (termValue h e) (eulerPoint t) -
          readGaussian (rowWeight p y h S H (num (s*termValue H e-u+i))) e‖ ≤ E at row
        have ee : (δ : ℂ)*F t =
            ((Complex.I/(s : ℂ))*smoothingKernel (termValue y e) Y (termValue h e) (eulerPoint t))*g t := by
          simp only [δ,F,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast]
          ring
        change ‖(δ : ℂ)*F t - _*g t‖ ≤ _
        rw [ee,← sub_mul,norm_mul]
        exact mul_le_mul row (hBound t hnode) (norm_nonneg _) (by positivity)
      _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; push_cast; ring
  calc
    _ = ‖((∫ t in -T..T, F t)-ideal)+(ideal-sampledWindow p y h S H U e g)‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add quad phase)
    _ = _ := by dsimp only [E,δ]; push_cast; ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourQuadrature
