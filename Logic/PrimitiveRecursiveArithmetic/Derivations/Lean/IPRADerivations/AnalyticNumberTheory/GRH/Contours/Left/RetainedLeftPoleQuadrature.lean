import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftPoleGridReading
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourQuadrature

/-!
# Original signed unit-bin quadrature

The fixed abscissa uses the original mark. At the report height clock,
quadrature loses at most one unit on each signed bin and numerator
rounding adds at most one more unit over any selected root mask.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftPoleQuadrature

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open QuarticTaylorContour (bottom)
open RetainedRectangleRootSelection (physicalRoot)
open RetainedSelectedMeshSchedule (reportHeightDivisions read_report_divisions)
open RetainedHorizontalPassingMark (valueRounding)
open RetainedLeftPoleGrid (poleAt)
open RetainedLeftPoleGridReading (ordinate read_rounded_pole)
open RetainedRightContourQuadrature (equal_mesh_error)
open OneSidedLeftMesh (safetyRadius safetyRadius_pos abscissa binCost)
open OneSidedHorizontalMean (continuous_majorant)
open OneSidedHorizontalMesh (horizontalDivisions truncatedPole_vertical_change)
open OneSidedPoleAverage (leftMajorant truncatedPole)
open StandardArithmetic (eval_succ)
open StandardGaussianFiniteFolds (eval_numeral)
open MeasureTheory Set
open scoped BigOperators Interval

variable {n : ℕ}

private theorem majorant_vertical_change {ι : Type*} (P : Finset ι) (α : ι → ℂ)
    (d η x : ℝ) (hη : 0 < η) (t u : ℝ) :
    |leftMajorant P α d η ⟨x,t⟩-leftMajorant P α d η ⟨x,u⟩| ≤
      ((P.card : ℝ)/η^2)*|t-u| := by
  simp only [leftMajorant, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  have normBound := Finset.abs_sum_le_sum_abs
    (fun i => truncatedPole (α i) η ⟨x,t⟩-truncatedPole (α i) η ⟨x,u⟩) P
  refine normBound.trans ((Finset.sum_le_sum fun i _ => truncatedPole_vertical_change (α i) hη x t u).trans ?_)
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring_nf
  exact le_rfl

private theorem bin_mesh_error {ι : Type*} (P : Finset ι) (α : ι → ℂ) (d η x : ℝ)
    (j Q : ℕ) (top : Bool) (hη : 0 < η) (hQ : 0 < Q) :
    let δ : ℝ := 1/(Q : ℝ)
    |binCost P α (bottom (j,top)) d η x -
      δ*∑ i ∈ Finset.range Q, leftMajorant P α d η ⟨x,ordinate j Q i top⟩| ≤
      (Q : ℝ)*((P.card : ℝ)/η^2)*δ^2 := by
  intro δ
  let F := fun t : ℝ => leftMajorant P α d η ⟨x,t⟩
  let G := fun t : ℝ => F (if top then t else -t)
  let q : ℝ := Q
  have qpos : 0 < q := Nat.cast_pos.mpr hQ
  have dpos : 0 ≤ δ := by dsimp only [δ]; positivity
  have endpoint : (j : ℝ)+q*δ = j+1 := by
    dsimp only [q, δ]
    field_simp [qpos.ne']
  have continuousLine : Continuous (fun t : ℝ => (⟨x,t⟩ : ℂ)) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
  have fc : Continuous F := (continuous_majorant P α d hη).comp continuousLine
  have gc : Continuous G := by
    cases top
    · exact fc.comp continuous_neg
    · exact fc
  have lip (t u : ℝ) : |G t-G u| ≤ ((P.card : ℝ)/η^2)*|t-u| := by
    cases top
    · simpa only [G, F, Bool.false_eq_true, if_false, neg_sub_neg, abs_sub_comm u t] using
        majorant_vertical_change P α d η x hη (-t) (-u)
    · exact majorant_vertical_change P α d η x hη t u
  have integral : (∫ t : ℝ in (j : ℝ)..(j+1), G t) = binCost P α (bottom (j,top)) d η x := by
    cases top
    · change (∫ t : ℝ in (j : ℝ)..(j+1), F (-t)) = ∫ t : ℝ in (-(j : ℝ)-1)..(-(j : ℝ)-1+1), F t
      rw [intervalIntegral.integral_comp_neg, show -(j : ℝ)-1+1 = -(j : ℝ) by ring]
      congr 1
      ring
    · rfl
  have node (i : ℕ) : G ((j : ℝ)+(i : ℝ)*δ) = F (ordinate j Q i top) := by
    simp only [G, ordinate, δ, one_div, div_eq_mul_inv, _root_.one_mul]
  have normCast (t u : ℝ) : ‖(t : ℂ)-(u : ℂ)‖ = |t-u| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have error := equal_mesh_error (fun t => ((G t : ℝ) : ℂ)) (j : ℝ) δ ((P.card : ℝ)/η^2) Q dpos
    (Complex.continuous_ofReal.comp gc).continuousOn (fun t _ u _ =>
      (normCast (G t) (G u)).le.trans (lip t u)) (div_nonneg (Nat.cast_nonneg _) (sq_nonneg η))
  change ‖(∫ t : ℝ in (j : ℝ)..((j : ℝ)+q*δ), ((G t : ℝ) : ℂ)) -
    ∑ i ∈ Finset.range Q, (δ : ℂ)*((G ((j : ℝ)+(i : ℝ)*δ) : ℝ) : ℂ)‖ ≤ _ at error
  rw [endpoint, intervalIntegral.integral_ofReal] at error
  simp_rw [node, ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, ← Finset.mul_sum, integral] at error
  exact error

/-- The finite rounded score for the signed bin estimates the literal
regularized majorant integral at the original abscissa. The root mask
can be any subset of the returned occurrences. -/
theorem report_bin_cost_error (J j R N a : PTm n) (top : Bool) (P : Finset ℕ)
    (e : Fin n → ℕ) (d : ℝ) (hN : 0 < termValue N e) (hP : P.card ≤ termValue (length R) e) :
    let Q := termValue (reportHeightDivisions R) e
    let W := termValue (valueRounding R) e
    let η := safetyRadius (termValue (length R) e)
    let x := abscissa (termValue N e) (termValue a e)
    let α := fun r => physicalRoot (entry R (num r)) J e
    let sample := fun i r => (termValue (poleAt J j R N a (num i) (entry R (num r)) top) e : ℝ)/W
    let score := (850*d+2) + (1/(Q : ℝ))*∑ i ∈ Finset.range Q, ∑ r ∈ P, sample i r
    let cost := binCost P α (bottom (termValue j e,top)) d η x
    cost ≤ score+1 ∧ score ≤ cost+2 := by
  intro Q W η x α sample score cost
  let L := termValue (length R) e
  let δ : ℝ := 1/(Q : ℝ)
  let F := fun i : ℕ => leftMajorant P α d η ⟨x,ordinate (termValue j e) Q i top⟩
  let exactScore := δ*∑ i ∈ Finset.range Q, F i
  have qread : Q = horizontalDivisions L := (read_report_divisions R zero zero zero e).2.1
  have wread : W = L+1 := by simp only [W, L, valueRounding, eval_succ, Nat.succ_eq_add_one]
  have qpos : 0 < Q := by
    rw [qread]
    exact Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos L))
  have qr : (0 : ℝ) < Q := Nat.cast_pos.mpr qpos
  have wr : (0 : ℝ) < W := Nat.cast_pos.mpr (wread.symm ▸ Nat.succ_pos L)
  have ypos : 0 < η := safetyRadius_pos L
  have dr : 0 ≤ δ := one_div_nonneg.2 qr.le
  have dq : δ*(Q : ℝ) = 1 := one_div_mul_cancel qr.ne'
  have Lpos : (0 : ℝ) < (L : ℝ)+1 := _root_.add_pos_of_nonneg_of_pos (Nat.cast_nonneg L) zero_lt_one
  have count : (P.card : ℝ) ≤ (L : ℝ)+1 := by exact_mod_cast hP.trans (Nat.le_succ _)
  have roundBound : (P.card : ℝ)/W ≤ 1 := (div_le_one wr).2 (by simpa [wread] using count)
  have error := bin_mesh_error P α d η x (termValue j e) Q top ypos qpos
  have meshEq : (Q : ℝ)*((P.card : ℝ)/η^2)*δ^2 = (P.card : ℝ)/((L : ℝ)+1) := by
    dsimp only [δ, η]
    rw [qread]
    simp only [horizontalDivisions, safetyRadius, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
      Nat.cast_ofNat, Nat.cast_one]
    field_simp [Lpos.ne']
    dsimp only [L]
    ring
  have meshBound : |cost-exactScore| ≤ 1 := by
    change |cost-exactScore| ≤ (Q : ℝ)*((P.card : ℝ)/η^2)*δ^2 at error
    rw [meshEq] at error
    exact error.trans ((div_le_one Lpos).2 count)
  have sample_error (i r : ℕ) :
      let realCost := truncatedPole (α r) η ⟨x,ordinate (termValue j e) Q i top⟩
      realCost ≤ sample i r ∧ sample i r < realCost+1/(W : ℝ) := by
    simpa only [α, η, x, sample, Q, W, eval_numeral] using
      read_rounded_pole J j R N a (num i) (entry R (num r)) top e hN
  have expand : exactScore = (850*d+2) +
      δ*∑ i ∈ Finset.range Q, ∑ r ∈ P, truncatedPole (α r) η ⟨x,ordinate (termValue j e) Q i top⟩ := by
    unfold exactScore F leftMajorant
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      _root_.mul_add, ← _root_.mul_assoc, dq, _root_.one_mul]
  have lo : exactScore ≤ score := by
    rw [expand]
    exact _root_.add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.range Q) fun i _ =>
      Finset.sum_le_sum (s := P) fun r _ => (sample_error i r).1) dr) (850*d+2)
  have hi : score ≤ exactScore+(P.card : ℝ)/W := by
    rw [expand]
    have sumBound := Finset.sum_le_sum (s := Finset.range Q) (fun i _ =>
      Finset.sum_le_sum (s := P) (fun r _ => (sample_error i r).2.le))
    have weighted := mul_le_mul_of_nonneg_left sumBound dr
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range,
      _root_.mul_add, ← _root_.mul_assoc, dq, _root_.one_mul, mul_one_div] at weighted
    exact (_root_.add_le_add_right weighted (850*d+2)).trans_eq (by ring)
  have pair := abs_sub_le_iff.1 meshBound
  constructor
  · linarith [pair.1]
  · linarith [pair.2]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftPoleQuadrature
