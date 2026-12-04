import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorApproximation
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Gaussian.GaussianGridRootBudget

/-!
# Split Gaussian-rational approximants on the actual one-sided disks

One polynomial works on the full inner disk. Gaussian-rational root rounding
preserves the degree budget and does not require distinct roots.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorSplit

open QuarticTaylorApproximation GaussianGridRootBudget GaussianTaylorGrid
open OneSidedSplitPolynomial OneSidedLeftMesh OneSidedLocalMajorant
open QuarticCharacterReading (character)
open FiniteCauchyApproximation Metric Polynomial Set
open scoped Interval BigOperators

/-- Both rounding and the analytic tail pay half of the requested error. -/
def coefficientDenominator (q J k : ℕ) : ℕ := denominator q J (k+1)

def rootCountBound (q J k : ℕ) : ℕ := terms q J (k+1)

def splitDenominator (q J k : ℕ) : ℕ :=
  rootDenominator (rootCountBound q J k) (coefficientDenominator q J k)
    (magnitude q J) (anchor J) (k+1)

private theorem centered_approximant_ne_zero (m J k : ℕ) (hm : Nat.Prime (4*m+1))
    (hk : 3 ≤ k) :
    shifted (snap (denominator (4*m+1) J k) ∘ coefficient (character m hm).LFunction
      (anchor J : ℂ) (outerRadius J)) 0 (terms (4*m+1) J k) ≠ 0 := by
  intro hzero
  let P := approximant m hm J k
  have hP : P.eval 2 = 0 := by
    change (shifted _ (anchor J : ℂ) _).eval 2 = _
    rw [eval_shifted_eq_eval_centered, hzero, eval_zero]
  have htwo : ‖(2 : ℂ)-(anchor J : ℂ)‖ ≤ innerRadius J :=
    mem_inner_disk_of_rectangle J (by norm_num) (by norm_num)
      (by simp [abs_zero]; positivity)
  have herr := approximant_error m J k hm htwo
  change ‖P.eval 2-(character m hm).LFunction 2‖ ≤ _ at herr
  rw [hP,zero_sub,norm_neg] at herr
  have hsmall : (1/2 : ℝ)^k ≤ 1/8 := by
    calc
      _ ≤ (1/2 : ℝ)^3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = _ := by norm_num
  have hlarge := QuarticApproximantDiskBounds.norm_at_two hm (z := 2) (by norm_num)
  exact (not_le_of_gt (by norm_num : (1/8 : ℝ) < 1/4)) (hlarge.trans (herr.trans hsmall))

/-- One indexed split Gaussian-rational polynomial with explicit root and
coefficient denominators and degree, at any value precision (2^{-k}) for (k≥2). -/
theorem exists_split_approximation (m J k : ℕ) (hm : Nat.Prime (4*m+1)) (hk : 2 ≤ k) :
    let q := 4*m+1
    let D := coefficientDenominator q J k
    let E := splitDenominator q J k
    let R := D*magnitude q J+3
    ∃ n : ℕ, ∃ u v : Fin n → ℤ, ∃ u₀ v₀ : ℤ, n ≤ rootCountBound q J k ∧
      (∀ i, |u i| ≤ (E*R : ℕ) ∧ |v i| ≤ (E*R : ℕ)) ∧
      |u₀| ≤ (D*magnitude q J : ℕ) ∧ |v₀| ≤ (D*magnitude q J : ℕ) ∧
      ∀ z, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J →
        ‖(splitPolynomial Finset.univ (fun i => (anchor J : ℂ)+point E (u i) (v i))
            (point D u₀ v₀)).eval z-(character m hm).LFunction z‖ ≤ (1/2 : ℝ)^k := by
  let q := 4*m+1
  let D := coefficientDenominator q J k
  let E := splitDenominator q J k
  let N := rootCountBound q J k
  let a := anchor J
  let co := coefficient (character m hm).LFunction (a : ℂ) (outerRadius J)
  have hD : 0 < D := by unfold D coefficientDenominator denominator; positivity
  obtain ⟨n,u,v,u₀,v₀,hn,hroots,hleadRe,hleadIm,hsplit⟩ :=
    exists_rounded_taylor_split co (a : ℂ) N D (magnitude q J) a (k+1) hD
      (fun j _ => cauchy_coefficient_norm_le m J hm j)
      (centered_approximant_ne_zero m J (k+1) hm (by omega))
  refine ⟨n,u,v,u₀,v₀,hn,hroots,hleadRe,hleadIm,fun z hz => ?_⟩
  let P := approximant m hm J (k+1)
  let Q := splitPolynomial Finset.univ (fun i => (a : ℂ)+point E (u i) (v i)) (point D u₀ v₀)
  have h₁ : ‖P.eval z-(character m hm).LFunction z‖ ≤ (1/2 : ℝ)^(k+1) :=
    approximant_error m J (k+1) hm hz
  have hza : ‖z-(a : ℂ)‖ ≤ a := hz.trans (sub_le_self _ (by norm_num))
  have h₂ : ‖Q.eval z-P.eval z‖ ≤ (1/2 : ℝ)^(k+1) := by
    have heq : (1/2 : ℝ)^(k+1) = 1/(2 : ℝ)^(k+1) := by simp only [one_div,inv_pow]
    rw [heq]
    dsimp only [Q,P,E,splitDenominator,approximant]
    exact hsplit z hza
  change ‖Q.eval z-(character m hm).LFunction z‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₂ h₁).trans_eq ?_)
  rw [pow_succ]
  ring

/-- Unconditional construction for the actual quartic weighted left line.
The reported degree cap and explicit Gaussian-rational grids apply to the
polynomial used in selecting the abscissa. -/
theorem exists_split_weighted_left_line {β : Type*} (bins : Finset β)
    (m J Y : ℕ) (hm : Nat.Prime (4*m+1))
    (bottom weight : β → ℝ) (index : β → ℕ) (center : β → ℂ)
    (hw : ∀ b ∈ bins, 0 ≤ weight b)
    (hcre : ∀ b ∈ bins, (center b).re = 2)
    (hcim : ∀ b ∈ bins, (center b).im = bottom b+1/2)
    (hheight : ∀ b ∈ bins, |(center b).im| ≤ (index b : ℝ)+1/2)
    (hindex : ∀ b ∈ bins, index b ≤ J) :
    let q := 4*m+1
    let D := coefficientDenominator q J 3
    let E := splitDenominator q J 3
    ∃ n : ℕ, ∃ u v : Fin n → ℤ, ∃ u₀ v₀ : ℤ, n ≤ rootCountBound q J 3 ∧
      let α := fun i => (anchor J : ℂ)+point E (u i) (v i)
      let lead := point D u₀ v₀
      let N := meshDivisions n J Y
      (∀ z, ‖z-(anchor J : ℂ)‖ ≤ innerRadius J →
        ‖(splitPolynomial Finset.univ α lead).eval z-(character m hm).LFunction z‖ ≤ 1/8) ∧
      ∃ i ≤ N, (∀ j : Fin n, safetyRadius n < |abscissa N i-(α j).re|) ∧
        (∑ b ∈ bins, weight b*(∫ t in bottom b..(bottom b+1),
          ‖phi Finset.univ α lead 0 ⟨abscissa N i,t⟩‖)) ≤
            2800*(∑ b ∈ bins, weight b*Real.log (1600*((4*m+1 : ℕ) : ℝ)*(index b+8)^2)) := by
  obtain ⟨n,u,v,u₀,v₀,hn,_,_,_,hApprox⟩ := exists_split_approximation m J 3 hm (by decide)
  have herr z hz : _ ≤ (1/8 : ℝ) := (hApprox z hz).trans_eq (by norm_num)
  refine ⟨n,u,v,u₀,v₀,hn,herr,?_⟩
  let α := fun i => (anchor J : ℂ)+point (splitDenominator (4*m+1) J 3) (u i) (v i)
  let lead := point (coefficientDenominator (4*m+1) J 3) u₀ v₀
  have hlocal b hb z hz :=
    let hcast : (index b : ℝ) ≤ (J : ℝ) := by exact_mod_cast hindex b hb
    herr z (left_disk_mem_inner_disk J (hcre b hb)
      ((hheight b hb).trans (_root_.add_le_add hcast le_rfl)) hz)
  have hline := QuarticApproximantDiskBounds.select_weighted_phi_of_quartic_approximation
    Finset.univ bins α lead m J Y hm bottom weight index center hw hcre hcim hheight hlocal
  dsimp at hline ⊢
  rw [Fintype.card_fin] at hline
  obtain ⟨i,hi,hsafe,hcost⟩ := hline
  exact ⟨i,hi,fun j => hsafe j (Finset.mem_univ j),hcost⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorSplit
