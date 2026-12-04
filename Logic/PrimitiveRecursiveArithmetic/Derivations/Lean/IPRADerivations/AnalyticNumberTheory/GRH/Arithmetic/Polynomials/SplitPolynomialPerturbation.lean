import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedSplitPolynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound

/-!
# Perturbation of a finite indexed split polynomial

An indexed factorization retains multiplicity. Uniform bounds on the affine
factors convert a per-root perturbation into an evaluation error, with an
explicit charge in the number of indexed roots.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SplitPolynomialPerturbation

open Polynomial OneSidedSplitPolynomial
open scoped BigOperators NNReal

private theorem norm_product_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) {U : ℝ}
    (hU : ∀ i ∈ s, ‖f i‖ ≤ U) :
    ‖∏ i ∈ s, f i‖ ≤ U ^ s.card := by
  rw [Complex.norm_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) hU

/-- Changing each factor by at most `ε` changes the finite product by
at most `s.card * ε * U^s.card` when all factors have norm at most `U`. -/
theorem norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (f g : ι → ℂ) {U ε : ℝ}
    (hU : 1 ≤ U) (hε : 0 ≤ ε)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ U) (hg : ∀ i ∈ s, ‖g i‖ ≤ U)
    (hdiff : ∀ i ∈ s, ‖f i - g i‖ ≤ ε) :
    ‖(∏ i ∈ s, f i) - (∏ i ∈ s, g i)‖ ≤ s.card * ε * U ^ s.card := by
  classical
  have hU₀ : 0 ≤ U := zero_le_one.trans hU
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hmem : a ∈ insert a s := Finset.mem_insert_self a s
    have hhf i hi := hf i (Finset.mem_insert_of_mem hi)
    have hhg i hi := hg i (Finset.mem_insert_of_mem hi)
    have hhdiff i hi := hdiff i (Finset.mem_insert_of_mem hi)
    let F := ∏ i ∈ s, f i
    let G := ∏ i ∈ s, g i
    have hG : ‖G‖ ≤ U ^ s.card := norm_product_le s g hhg
    have hFG : ‖F-G‖ ≤ s.card * ε * U ^ s.card := ih hhf hhg hhdiff
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    change ‖f a*F - g a*G‖ ≤ ((s.card+1 : ℕ) : ℝ) * ε * U ^ (s.card+1)
    rw [show f a*F - g a*G = f a*(F-G) + (f a-g a)*G by ring]
    calc
      _ ≤ ‖f a*(F-G)‖ + ‖(f a-g a)*G‖ := norm_add_le _ _
      _ ≤ U*(s.card*ε*U^s.card) + ε*U^s.card := by
        rw [norm_mul, norm_mul]
        exact add_le_add
          (mul_le_mul (hf a hmem) hFG (norm_nonneg _) hU₀)
          (mul_le_mul (hdiff a hmem) hG (norm_nonneg _) hε)
      _ ≤ U*(s.card*ε*U^s.card) + ε*U^(s.card+1) := by
        exact _root_.add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hU (Nat.le_succ _)) hε)
      _ = _ := by push_cast; rw [pow_succ]; ring

/-- With a fixed leading coefficient, only the affine factors contribute
to the error. Repeated roots are charged once per index. -/
theorem eval_sub_le_of_root_distances {ι : Type*} (s : Finset ι) (α β : ι → ℂ)
    (leading z : ℂ) {U ε : ℝ} (hU : 1 ≤ U) (hε : 0 ≤ ε)
    (hα : ∀ i ∈ s, ‖z - α i‖ ≤ U) (hβ : ∀ i ∈ s, ‖z - β i‖ ≤ U)
    (hclose : ∀ i ∈ s, ‖α i - β i‖ ≤ ε) :
    ‖(splitPolynomial s α leading).eval z - (splitPolynomial s β leading).eval z‖ ≤
      ‖leading‖ * (s.card * ε * U ^ s.card) := by
  simp only [eval_splitPolynomial, ← mul_sub, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply norm_prod_sub_prod_le s _ _ hU hε hα hβ
  intro i hi
  rw [show z - α i - (z - β i) = β i - α i by ring, norm_sub_rev]
  exact hclose i hi

/-- Factor the original polynomial as the same split representation used
by the left-contour bound, preserving its degree and root multiplicities. -/
theorem exists_indexed_split (P : Polynomial ℂ) :
    ∃ n : ℕ, ∃ roots : Fin n → ℂ, n = P.natDegree ∧
      splitPolynomial Finset.univ roots P.leadingCoeff = P ∧
      ∀ i, roots i ∈ P.roots := by
  let roots := P.roots.toList
  refine ⟨roots.length, fun i => roots[i.val], ?_, ?_, ?_⟩
  · exact (Multiset.length_toList _).trans IsAlgClosed.card_roots_eq_natDegree
  · rw [splitPolynomial, Fin.prod_univ_fun_getElem roots (fun a : ℂ => X - C a)]
    have hprod : (roots.map (fun a => X - C a)).prod =
        (P.roots.map (fun a => X - C a)).prod := by
      exact Multiset.prod_map_toList _ _
    rw [hprod]
    exact (IsAlgClosed.splits P).eq_prod_roots.symm
  · intro i
    exact Multiset.mem_toList.1 (List.getElem_mem i.isLt)

/-- The factorization also gives a uniform root magnitude bound expressed
in the coefficients of the input polynomial. -/
theorem exists_indexed_split_with_root_bound (P : Polynomial ℂ) (hP : P ≠ 0) :
    ∃ n : ℕ, ∃ roots : Fin n → ℂ, n = P.natDegree ∧
      splitPolynomial Finset.univ roots P.leadingCoeff = P ∧
      ∀ i, ‖roots i‖ < P.cauchyBound := by
  obtain ⟨n, roots, hn, hsplit, hroots⟩ := exists_indexed_split P
  refine ⟨n, roots, hn, hsplit, fun i => ?_⟩
  exact ((mem_roots hP).1 (hroots i)).norm_lt_cauchyBound hP

/-- A numerator grid of mesh `1/D` gives a root bound of `D*M+1`
once the leading coefficient pays at least one mesh unit. -/
theorem cauchyBound_le_of_coefficient_bounds (P : Polynomial ℂ) {D M : ℝ}
    (hD : 0 < D) (hM : 0 ≤ M) (hlead : 1/D ≤ ‖P.leadingCoeff‖)
    (hcoef : ∀ j < P.natDegree, ‖P.coeff j‖ ≤ M) :
    (P.cauchyBound : ℝ) ≤ D*M+1 := by
  let B : ℝ≥0 := ⟨M,hM⟩
  have hsup : (Finset.range P.natDegree).sup (fun j => ‖P.coeff j‖₊) ≤ B := by
    apply Finset.sup_le_iff.2
    intro j hj
    exact hcoef j (Finset.mem_range.1 hj)
  have hsup' : (↑((Finset.range P.natDegree).sup (fun j => ‖P.coeff j‖₊)) : ℝ) ≤ M := hsup
  have hlead' : 0 < ‖P.leadingCoeff‖ := (one_div_pos.2 hD).trans_le hlead
  simp only [Polynomial.cauchyBound, NNReal.coe_add, NNReal.coe_div, coe_nnnorm, NNReal.coe_one]
  refine _root_.add_le_add ?_ le_rfl
  apply (div_le_iff₀ hlead').2
  have hpay : 1 ≤ ‖P.leadingCoeff‖ * D := (div_le_iff₀ hD).1 hlead
  calc
    _ ≤ M := hsup'
    _ = M*1 := (mul_one M).symm
    _ ≤ M*(‖P.leadingCoeff‖*D) := mul_le_mul_of_nonneg_left hpay hM
    _ = D*M*‖P.leadingCoeff‖ := by ring

/-- A single perturbed split polynomial approximates a centered polynomial
on the whole small disk. The radius `R` pays for exact roots of the polynomial
in its centered variable. `approx` can be any certified coefficient grid. -/
theorem exists_shifted_indexed_split_of_root_approximation (P : Polynomial ℂ)
    (hP : P ≠ 0) (c : ℂ) (approx : ℂ → ℂ) {S R ε : ℝ}
    (hS : 0 ≤ S) (hR : (P.cauchyBound : ℝ) ≤ R) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hclose : ∀ x, ‖x‖ ≤ R → ‖approx x - x‖ ≤ ε) :
    ∃ n : ℕ, ∃ roots : Fin n → ℂ, n = P.natDegree ∧
      (∀ i, ‖roots i‖ ≤ R) ∧
      ∀ z, ‖z-c‖ ≤ S →
        ‖(splitPolynomial Finset.univ (fun i => c+approx (roots i)) P.leadingCoeff).eval z -
          P.eval (z-c)‖ ≤ ‖P.leadingCoeff‖ * (n * ε * (1+S+R)^n) := by
  obtain ⟨n, roots, hn, hsplit, hb⟩ := exists_indexed_split_with_root_bound P hP
  have hroot i := (hb i).le.trans hR
  have hR₀ : 0 ≤ R := (show (0 : ℝ) ≤ P.cauchyBound from NNReal.coe_nonneg _).trans hR
  refine ⟨n, roots, hn, hroot, ?_⟩
  intro z hz
  have heval := eval_sub_le_of_root_distances Finset.univ (approx ∘ roots) roots
    P.leadingCoeff (z-c) (U := 1+S+R) (by linarith) hε
    (fun i _ => ?_) (fun i _ => ?_) (fun i _ => hclose _ (hroot i))
  · have hshift :
        (splitPolynomial Finset.univ (fun i => c+approx (roots i)) P.leadingCoeff).eval z =
        (splitPolynomial Finset.univ (approx ∘ roots) P.leadingCoeff).eval (z-c) := by
      simp only [eval_splitPolynomial, Function.comp_apply, sub_sub]
    rw [hshift]
    rw [hsplit] at heval
    simpa only [Finset.card_univ, Fintype.card_fin] using heval
  · change ‖z-c - approx (roots i)‖ ≤ 1+S+R
    have hsum := norm_add_le (roots i) (approx (roots i)-roots i)
    rw [show roots i+(approx (roots i)-roots i) = approx (roots i) by ring] at hsum
    have hdiff := norm_sub_le (z-c) (approx (roots i))
    linarith [hroot i, hclose _ (hroot i)]
  · exact (norm_sub_le _ _).trans (by linarith [hroot i])

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SplitPolynomialPerturbation
