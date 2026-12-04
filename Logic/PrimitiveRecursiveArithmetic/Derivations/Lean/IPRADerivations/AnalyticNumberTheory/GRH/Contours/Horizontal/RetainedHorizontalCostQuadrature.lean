import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalCostSample
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourQuadrature

/-! # Explicit quadrature error for the original horizontal marked cost -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalCostQuadrature

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalMetric (qsub)
open RetainedHorizontalCostSample (reportPoint roundedNumerator report_sample_error)
open RetainedSelectedMeshSchedule (safetyDenominator)
open RetainedRectangleRootSelection (physicalRoot)
open RetainedRightContourQuadrature (equal_mesh_error)
open OneSidedPoleAverage (leftMajorant truncatedPole)
open OneSidedHorizontalMean (horizontalCost continuous_majorant)
open OneSidedHorizontalMesh (height horizontalDivisions)
open OneSidedLeftMesh (safetyRadius safetyRadius_pos)
open StandardGaussianFiniteFolds (eval_numeral)
open Set MeasureTheory
open scoped BigOperators Interval

variable {n : ℕ}

private theorem horizontal_pole_change (a : ℂ) {η : ℝ} (hη : 0 < η) (x y t : ℝ) :
    |truncatedPole a η ⟨x,t⟩-truncatedPole a η ⟨y,t⟩| ≤ |x-y|/η^2 := by
  let z : ℂ := ⟨x,t⟩
  let w : ℂ := ⟨y,t⟩
  let A := max ‖z-a‖ η
  let B := max ‖w-a‖ η
  have hA : 0 < A := hη.trans_le (le_max_right _ _)
  have hB : 0 < B := hη.trans_le (le_max_right _ _)
  have line : z-w = ((x-y : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [z,w]
  have gap : |A-B| ≤ |x-y| := by
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    simpa only [sub_sub_sub_cancel_right, line, Complex.norm_real, Real.norm_eq_abs] using
      abs_norm_sub_norm_le (z-a) (w-a)
  have den : η^2 ≤ A*B := by
    rw [pow_two]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) hη.le hA.le
  have inv_eq : A⁻¹-B⁻¹ = (B-A)/(A*B) := by field_simp
  change |A⁻¹-B⁻¹| ≤ _
  rw [inv_eq, abs_div, abs_of_pos (mul_pos hA hB), abs_sub_comm B A]
  exact (div_le_div_of_nonneg_right gap (mul_nonneg hA.le hB.le)).trans
    (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hη _) den)

private theorem horizontal_majorant_change {ι : Type*} (P : Finset ι) (α : ι → ℂ)
    (d η t : ℝ) (hη : 0 < η) (x y : ℝ) :
    |leftMajorant P α d η ⟨x,t⟩-leftMajorant P α d η ⟨y,t⟩| ≤
      ((P.card : ℝ)/η^2)*|x-y| := by
  simp only [leftMajorant,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  have first := Finset.abs_sum_le_sum_abs
    (fun i => truncatedPole (α i) η ⟨x,t⟩-truncatedPole (α i) η ⟨y,t⟩) P
  refine first.trans ((Finset.sum_le_sum (fun i _ => horizontal_pole_change (α i) hη x y t)).trans ?_)
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring_nf
  exact le_rfl

private theorem horizontal_majorant_mesh {ι : Type*} (P : Finset ι) (α : ι → ℂ)
    (d η t : ℝ) (hη : 0 < η) (Q : ℕ) (hQ : 0 < Q) :
    let δ : ℝ := 7/(4*(Q : ℝ))
    |horizontalCost P α d η t -
      δ*∑ i ∈ Finset.range Q, leftMajorant P α d η ⟨1/4+(i : ℝ)*δ,t⟩| ≤
      (Q : ℝ)*((P.card : ℝ)/η^2)*δ^2 := by
  intro δ
  let F := fun x : ℝ => leftMajorant P α d η ⟨x,t⟩
  have qpos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ
  have positive : 0 ≤ δ := by dsimp only [δ]; positivity
  have endpoint : (1/4 : ℝ)+(Q : ℝ)*δ = 2 := by
    dsimp only [δ]
    field_simp [qpos.ne']; norm_num
  have line : Continuous (fun x : ℝ => (⟨x,t⟩ : ℂ)) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have fc : Continuous F := (continuous_majorant P α d hη).comp line
  have gc : Continuous (fun x => ((F x : ℝ) : ℂ)) := Complex.continuous_ofReal.comp fc
  have lip := horizontal_majorant_change P α d η t hη
  have v := equal_mesh_error (fun x => ((F x : ℝ) : ℂ)) (1/4) δ ((P.card : ℝ)/η^2) Q
    positive gc.continuousOn (fun x _ y _ => by
      simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using lip x y) (by positivity)
  rw [endpoint, intervalIntegral.integral_ofReal] at v
  simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs, ← Finset.mul_sum] at v
  exact v

/-- The original integral differs from the rounded row cost only by the
explicit mesh and sample rounding errors. The height and safety radius
are the original marked parameters. -/
theorem report_side_cost_error (J R b Q W : PTm n) (top : Bool) (P : Finset ℕ) (e : Fin n → ℕ)
    (d : ℝ) (hQ : 0 < termValue Q e) (hW : 0 < termValue W e) :
    let η := safetyRadius (termValue (length R) e)
    let T := height (termValue J e) (horizontalDivisions (termValue (length R) e)) (termValue b e)
    let t := if top then T else -T
    let δ : ℝ := 7/(4*(termValue Q e : ℝ))
    let α := fun j => physicalRoot (entry R (num j)) J e
    let cost := horizontalCost P α d η t
    let sample := fun i j => (termValue (roundedNumerator W (safetyDenominator R)
      (qsub (reportPoint J R b Q (num i) top) (entry R (num j)))) e : ℝ)/termValue W e
    let score := 7/4*(850*d+2) + δ*∑ i ∈ Finset.range (termValue Q e), ∑ j ∈ P, sample i j
    let meshError := (termValue Q e : ℝ)*((P.card : ℝ)/η^2)*δ^2
    let roundingError := 7/4*((P.card : ℝ)/termValue W e)
    cost ≤ score+meshError ∧ score ≤ cost+meshError+roundingError := by
  intro η T t δ α cost sample score meshError roundingError
  let q := termValue Q e
  let F := fun x : ℝ => leftMajorant P α d η ⟨x,t⟩
  let regular := δ*∑ i ∈ Finset.range q, F (1/4+(i : ℝ)*δ)
  have heta : 0 < η := safetyRadius_pos _
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have paid : (q : ℝ)*δ = 7/4 := by
    have hq : (0 : ℝ) < termValue Q e := Nat.cast_pos.mpr hQ
    dsimp only [q,δ]
    field_simp [hq.ne']
  have mesh : |cost-regular| ≤ meshError := horizontal_majorant_mesh P α d η t heta q hQ
  have hx (i : ℕ) : (1/4 : ℝ)+(i : ℝ)*δ = 1/4+7*(i : ℝ)/(4*termValue Q e) := by
    dsimp only [δ]
    ring
  have sampled (i j : ℕ) :
      truncatedPole (α j) η ⟨1/4+(i : ℝ)*δ,t⟩ ≤ sample i j ∧
        sample i j ≤ truncatedPole (α j) η ⟨1/4+(i : ℝ)*δ,t⟩+1/termValue W e := by
    have h := report_sample_error J R b Q (num i) W (entry R (num j)) top e hQ hW
    rw [hx]
    exact ⟨by simpa only [η,t,T,α,sample,eval_numeral] using h.1,
      by simpa only [η,t,T,α,sample,eval_numeral] using h.2.le⟩
  have read_regular :
      regular = 7/4*(850*d+2)+δ*∑ i ∈ Finset.range q,
        ∑ j ∈ P, truncatedPole (α j) η ⟨1/4+(i : ℝ)*δ,t⟩ := by
    dsimp only [regular,F,leftMajorant]
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,_root_.mul_add, ← _root_.mul_assoc,
      _root_.mul_comm δ (q : ℝ),paid]
  have low : regular ≤ score := by
    rw [read_regular]
    exact _root_.add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (sampled i j).1) hδ)
  have hi : score ≤ regular+roundingError := by
    have sup := Finset.sum_le_sum (s := Finset.range q) fun i _ =>
      Finset.sum_le_sum (s := P) fun j _ => (sampled i j).2
    have total := mul_le_mul_of_nonneg_left sup hδ
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,_root_.mul_add] at total
    rw [show δ * ((q : ℝ)*((P.card : ℝ)*(1/termValue W e))) = roundingError by
      rw [← _root_.mul_assoc, _root_.mul_comm δ (q : ℝ), paid]
      dsimp only [roundingError]
      ring] at total
    rw [read_regular]
    dsimp only [score]
    linarith
  obtain ⟨left, right⟩ := abs_le.1 mesh
  exact ⟨by linarith, by linarith⟩

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalCostQuadrature
