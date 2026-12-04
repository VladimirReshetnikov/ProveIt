import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourFoldReading

/-! # Quantitative quadrature on the literal horizontal mesh -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourQuadrature

open_ipra
open Set MeasureTheory
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open StandardArithmetic (eval_add eval_mul eval_monus eval_two)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (eval_numeral)
open ComplexQuarticTableReading (imaginaryArgument)
open OneSidedHorizontalError (smoothingKernel)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedHorizontalContourKernel (rowWeight)
open RetainedHorizontalContourKernelReading (horizontalPoint row_weight_error)
open RetainedHorizontalContourFoldReading (sampledHorizontal)
open RetainedRightContourQuadrature (equal_mesh_error)
open scoped BigOperators Interval

variable {n : ℕ}

/-- Combine the literal horizontal kernel error with the left-endpoint
quadrature error on the exact interval from `L/S` to `2`. -/
theorem sampled_horizontal_error (p y h S L a b : PTm n) (e : Fin n → ℕ)
    (g : ℝ → ℂ) (B C : ℝ)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e) (hS : 0 < termValue S e)
    (hL : termValue L e ≤ 2*termValue S e) (ht : termValue a e ≠ termValue b e) (hC : 0 ≤ C) :
    let s := termValue S e
    let left := (termValue L e : ℝ)/s
    let T := imaginaryArgument (termValue a e) (termValue b e) s
    let N := termValue (rowCount S L) e
    let Y := termValue y e+termValue h e
    let F := fun x => smoothingKernel (termValue y e) Y (termValue h e) ⟨x,T⟩*g x
    ContinuousOn F (Icc left 2) →
    (∀ x ∈ Icc left 2, ∀ u ∈ Icc left 2, ‖F x-F u‖ ≤ C*|x-u|) →
    (∀ x ∈ Icc left 2, ‖g x‖ ≤ B) →
    ‖(∫ x in left..2, F x)-sampledHorizontal p y h S L a b e g‖ ≤
      (N : ℝ)*(C/(s : ℝ)^2+
        2*B*((Y : ℝ)^3+(termValue y e : ℝ)^3)/
          ((termValue h e : ℝ)*s*T^2*(2 : ℝ)^(termValue p e))) := by
  let s := termValue S e
  let l := termValue L e
  let left := (l : ℝ)/s
  let T := imaginaryArgument (termValue a e) (termValue b e) s
  let N := termValue (rowCount S L) e
  let Y := termValue y e+termValue h e
  let F := fun x => smoothingKernel (termValue y e) Y (termValue h e) ⟨x,T⟩*g x
  let δ : ℝ := 1/s
  let E : ℝ := 2*((Y : ℝ)^3+(termValue y e : ℝ)^3)/
    ((termValue h e : ℝ)*s*T^2*(2 : ℝ)^(termValue p e))
  let x := fun j : ℕ => ((l : ℝ)+(j : ℝ))/s
  have hδ : 0 ≤ δ := by positivity
  have count : N = 2*s-l := by simp only [N,rowCount,l,s,eval_monus,eval_mul,eval_two]
  have hs : (s : ℝ) ≠ 0 := by positivity
  have last : left+(N : ℝ)*δ = 2 := by
    rw [count,Nat.cast_sub hL,Nat.cast_mul,Nat.cast_ofNat]
    dsimp only [left,δ]
    field_simp
    ring
  have first (j : ℕ) : left+(j : ℝ)*δ = x j := by
    dsimp only [left,δ,x]
    ring
  change ContinuousOn F (Icc left 2) →
    (∀ x ∈ Icc left 2, ∀ u ∈ Icc left 2, ‖F x-F u‖ ≤ C*|x-u|) →
    (∀ x ∈ Icc left 2, ‖g x‖ ≤ B) →
    ‖(∫ u in left..2, F u)-sampledHorizontal p y h S L a b e g‖ ≤
      (N : ℝ)*(C/(s : ℝ)^2+
        2*B*((Y : ℝ)^3+(termValue y e : ℝ)^3)/
          ((termValue h e : ℝ)*s*T^2*(2 : ℝ)^(termValue p e)))
  intro hCont hLip hBound
  have quad := equal_mesh_error F left δ C N hδ (by rw [last]; exact hCont)
    (by rw [last]; exact hLip) hC
  rw [last] at quad
  simp_rw [first] at quad
  let ideal := ∑ j ∈ Finset.range N, (δ : ℂ)*F (x j)
  have sample : ‖ideal-sampledHorizontal p y h S L a b e g‖ ≤ (N : ℝ)*E*B := by
    dsimp only [ideal,sampledHorizontal]
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ Finset.range N, ‖(δ : ℂ)*F (x j)-
          readGaussian (rowWeight p y h (L+num j) S a b) e*g (x j)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range N, E*B := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.1 hj
        have hm : x j ∈ Icc left 2 := by
          rw [← first]
          constructor
          · exact le_add_of_nonneg_right (mul_nonneg (by positivity) hδ)
          · have hj'' : (j : ℝ) ≤ N := by exact_mod_cast hj'.le
            exact (_root_.add_le_add_right (mul_le_mul_of_nonneg_right hj'' hδ) left).trans_eq last
        have hidx : termValue (L+num j) e ≤ 2*s := by
          rw [eval_add,eval_numeral]
          rw [count] at hj'
          omega
        have phase := row_weight_error p y h (L+num j) S a b e hy hh hS hidx ht
        simp only [eval_add,eval_numeral,horizontalPoint,Nat.cast_add] at phase
        have phase' : ‖(δ : ℂ)*smoothingKernel (termValue y e) Y (termValue h e) ⟨x j,T⟩-
            readGaussian (rowWeight p y h (L+num j) S a b) e‖ ≤ E := by
          simpa only [δ,T,x,l,s,E,Y,Nat.cast_add] using phase
        change ‖(δ : ℂ)*(smoothingKernel (termValue y e) Y (termValue h e) ⟨x j,T⟩*g (x j))-
          readGaussian (rowWeight p y h (L+num j) S a b) e*g (x j)‖ ≤ E*B
        rw [← _root_.mul_assoc,← sub_mul,norm_mul]
        exact mul_le_mul phase' (hBound (x j) hm) (norm_nonneg _) (by positivity)
      _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
  calc
    _ = ‖((∫ u in left..2, F u)-ideal)+(ideal-sampledHorizontal p y h S L a b e g)‖ :=
      by rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add quad sample)
    _ = _ := by dsimp only [E,δ]; ring

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourQuadrature
