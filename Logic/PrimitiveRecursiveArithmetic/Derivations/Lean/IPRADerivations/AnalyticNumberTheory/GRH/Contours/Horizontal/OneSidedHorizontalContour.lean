import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.OneSidedHorizontalMesh
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedRadiusChoice
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorDiskError

/-!
# Horizontal edges for the computed quartic approximant

Select root sublists at the two actual disk centers and apply the common
height to the regularized logarithmic derivative. The resulting finite
mesh height is in the ordinary complex model, with explicit separation
from every root returned by the scheduled rational split.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedHorizontalContour

open MeasureTheory Metric Set
open OneSidedSplitPolynomial OneSidedLocalMajorant OneSidedPoleAverage
open OneSidedHorizontalMean OneSidedLeftMesh OneSidedHorizontalMesh OneSidedRadiusChoice
open scoped Interval BigOperators

/-- The bounded majorant controls the actual integral on a retained horizontal line. -/
theorem integral_phi_le_horizontalCost {ι : Type*} [DecidableEq ι]
    (s picked : Finset ι) (α : ι → ℂ) (leading δ c : ℂ) (q j : ℕ) (hq : 0 < q)
    {R η : ℝ} (hRlo : 123/64 < R) (hRhi : R < 77/40) (hsub : picked ⊆ s)
    (hinside : ∀ i ∈ picked, ‖c-α i‖ ≤ R)
    (houtside : ∀ i ∈ s, i ∉ picked → R ≤ ‖c-α i‖)
    (hbound : ∀ z ∈ sphere c (63/32),
      ‖(splitPolynomial s α leading).eval z‖ ≤ 200*(q : ℝ)*(j+8)^2)
    (hcenter : 1/8 ≤ ‖(splitPolynomial s α leading).eval c‖)
    (t : ℝ) (ht : |t-c.im| ≤ 1/2) (htop : 1 ≤ |t|) (hc : c.re = 2)
    (hδ : ‖δ‖ ≤ 1) (hη : 0 < η) (hsep : ∀ i ∈ s, η ≤ |t-(α i).im|) :
    (∫ x : ℝ in (1/4)..2, ‖phi s α leading δ ⟨x,t⟩‖) ≤
      horizontalCost picked α (Real.log (1600*(q : ℝ)*(j+8)^2)) η t := by
  let w := fun x : ℝ => (⟨x,t⟩ : ℂ)
  let d := Real.log (1600*(q : ℝ)*(j+8)^2)
  have hw : Continuous w :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hno (x : ℝ) (i : ι) (hi : i ∈ s) : w x-α i ≠ 0 := by
    have hb := Complex.abs_im_le_norm (w x-α i)
    change |t-(α i).im| ≤ ‖w x-α i‖ at hb
    exact norm_pos_iff.1 (hη.trans_le ((hsep i hi).trans hb))
  have hone (x : ℝ) : w x-1 ≠ 0 := by
    have hb := Complex.abs_im_le_norm (w x-1)
    rw [Complex.sub_im,Complex.one_im,sub_zero] at hb
    exact norm_pos_iff.1 ((zero_lt_one.trans_le htop).trans_le hb)
  have hleading : leading ≠ 0 := by
    intro eq
    simp [eval_splitPolynomial,eq] at hcenter
    linarith
  have hΦ (x : ℝ) : phi s α leading δ (w x) =
      -(∑ i ∈ s, (w x-α i)⁻¹)+δ/(w x-1) := by
    rw [phi,split_logDeriv _ _ _ _ hleading (fun i hi => sub_ne_zero.1 (hno x i hi))]
  have hΦc : Continuous (fun x => ‖phi s α leading δ (w x)‖) := by
    simp_rw [hΦ]
    refine ((continuous_finsetSum s fun i hi => (hw.sub continuous_const).inv₀
      (fun x => hno x i hi)).neg.add (continuous_const.div (hw.sub continuous_const) hone)).norm
  have hmc : Continuous (fun x => leftMajorant picked α d η (w x)) :=
    (continuous_majorant picked α d hη).comp hw
  refine intervalIntegral.integral_mono_on (by norm_num) (hΦc.intervalIntegrable _ _)
    (hmc.intervalIntegrable _ _) ?_
  intro x hx
  have hd : ‖w x-c‖ ≤ 233/128 := unit_bin_distance hc hx.1 hx.2 ht
  exact phi_bounded_by_horizontal_majorant s picked α leading δ c q j hq hRlo hRhi hsub hinside houtside
    hbound hcenter hd htop hδ hη hsep

theorem reportCharge_ge_one (q j : ℕ) (hq : 0 < q) :
    1 ≤ Real.log (1600*(q : ℝ)*(j+8)^2) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hj : (8 : ℝ) ≤ (j : ℝ)+8 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hsq : (64 : ℝ) ≤ ((j : ℝ)+8)^2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hq1 (sq_nonneg ((j : ℝ)+8))
  have hbig : (3 : ℝ) ≤ 1600*(q : ℝ)*(j+8)^2 := by linarith
  apply (Real.le_log_iff_exp_le (by positivity)).2
  exact Real.exp_one_lt_three.le.trans hbig

/-- Select the original horizontal edges directly from the two local disk inputs. -/
theorem select_horizontal_phi_from_disks {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (α : ι → ℂ) (leading δ : ℂ) (q J : ℕ) (hq : 0 < q) (hJ : 1 ≤ J)
    (hδ : ‖δ‖ ≤ 1) (top bottom : ℂ)
    (hTopRe : top.re = 2) (hBottomRe : bottom.re = 2)
    (hTopIm : top.im = (J : ℝ)+1/2) (hBottomIm : bottom.im = -((J : ℝ)+1/2))
    (hTopBound : ∀ z ∈ sphere top (63/32),
      ‖(splitPolynomial s α leading).eval z‖ ≤ 200*(q : ℝ)*(J+8)^2)
    (hBottomBound : ∀ z ∈ sphere bottom (63/32),
      ‖(splitPolynomial s α leading).eval z‖ ≤ 200*(q : ℝ)*(J+8)^2)
    (hTopCenter : 1/8 ≤ ‖(splitPolynomial s α leading).eval top‖)
    (hBottomCenter : 1/8 ≤ ‖(splitPolynomial s α leading).eval bottom‖) :
    let η := safetyRadius s.card
    let N := horizontalDivisions s.card
    ∃ i ≤ N, let T := height J N i
      T ∈ Icc (J : ℝ) (J+1) ∧
      (∀ j ∈ s, η < |T-(α j).im| ∧ η < |-T-(α j).im|) ∧
      (∫ x : ℝ in (1/4)..2, ‖phi s α leading δ ⟨x,T⟩‖) +
        (∫ x : ℝ in (1/4)..2, ‖phi s α leading δ ⟨x,-T⟩‖) ≤
          7200*Real.log (1600*(q : ℝ)*(J+8)^2) := by
  dsimp only
  let d := Real.log (1600*(q : ℝ)*(J+8)^2)
  let N := horizontalDivisions s.card
  have hd : 1 ≤ d := reportCharge_ge_one q J hq
  obtain ⟨a,ha,p,hp,hpi,hpo⟩ := exists_root_partition s α top
  obtain ⟨b,hb,r,hr,hri,hro⟩ := exists_root_partition s α bottom
  have hA := radius_between ha
  have hB := radius_between hb
  have hpCount : (p.card : ℝ) ≤ 45*d :=
    (contour_root_caps s p ∅ α leading top q J hp (Finset.empty_subset _)
      (fun i hi => ((hpi i hi).trans hA.2).le) (by simp) hTopBound hTopCenter).1
  have hrCount : (r.card : ℝ) ≤ 45*d :=
    (contour_root_caps s r ∅ α leading bottom q J hr (Finset.empty_subset _)
      (fun i hi => ((hri i hi).trans hB.2).le) (by simp) hBottomBound hBottomCenter).1
  obtain ⟨i,hi,hT,hSep,hCost⟩ :=
    select_horizontal_height s p r α J hd hp hr hpCount hrCount
  refine ⟨i,hi,hT,hSep,?_⟩
  let T := height J N i
  have ht1 : (1 : ℝ) ≤ T := (by exact_mod_cast hJ : (1 : ℝ) ≤ J).trans hT.1
  have ht0 : 0 ≤ T := zero_le_one.trans ht1
  have htTop : |T-top.im| ≤ 1/2 := by
    rw [hTopIm]
    exact abs_le.2 ⟨by linarith [hT.1],by linarith [hT.2]⟩
  have htBottom : |-T-bottom.im| ≤ 1/2 := by
    rw [hBottomIm,show -T - -((J : ℝ)+1/2) = -(T-((J : ℝ)+1/2)) by ring,abs_neg,← hTopIm]
    exact htTop
  have htAbs : 1 ≤ |T| := by rwa [abs_of_nonneg ht0]
  have htNegAbs : 1 ≤ |-T| := by rwa [abs_neg]
  have hη := safetyRadius_pos s.card
  have hTop := integral_phi_le_horizontalCost s p α leading δ top q J hq hA.1 hA.2 hp
    (fun j hj => (hpi j hj).le) (fun j hj hn => (hpo j hj hn).le) hTopBound hTopCenter
    T htTop htAbs hTopRe hδ hη (fun j hj => (hSep j hj).1.le)
  have hBottom := integral_phi_le_horizontalCost s r α leading δ bottom q J hq hB.1 hB.2 hr
    (fun j hj => (hri j hj).le) (fun j hj hn => (hro j hj hn).le) hBottomBound hBottomCenter
    (-T) htBottom htNegAbs hBottomRe hδ hη (fun j hj => (hSep j hj).2.le)
  exact (add_le_add hTop hBottom).trans hCost

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardGaussian (readGaussian)
open QuarticTaylorDiskProgram (leading reportRoots)

/-- The same returned Gaussian-rational root list has a common clear rational
height and the two original horizontal logarithmic-derivative integrals obey
the report's budget. Both end disks are supplied by the computed approximant. -/
theorem report_horizontal_phi {n : ℕ} (m J k : PTm n) (e : Fin n → ℕ)
    (hm : Nat.Prime (4*termValue m e+1)) (hk : 3 ≤ termValue k e)
    (hJ : 1 ≤ termValue J e) :
    let s := Finset.range (termValue (length (reportRoots m J k)) e)
    let α := fun i => readGaussian (entry (reportRoots m J k) (num i)) e
    let leadingValue := readGaussian (leading m J k) e
    let N := horizontalDivisions s.card
    let η := safetyRadius s.card
    ∃ i ≤ N, let T := height (termValue J e) N i
      T ∈ Icc (termValue J e : ℝ) ((termValue J e : ℝ)+1) ∧
      (∀ j ∈ s, η < |T-(α j).im| ∧ η < |-T-(α j).im|) ∧
      (∫ x : ℝ in (1/4)..2, ‖phi s α leadingValue 0 ⟨x,T⟩‖) +
        (∫ x : ℝ in (1/4)..2, ‖phi s α leadingValue 0 ⟨x,-T⟩‖) ≤
          7200*Real.log (1600*((4*termValue m e+1 : ℕ) : ℝ)*((termValue J e : ℝ)+8)^2) := by
  dsimp only
  let j := termValue J e
  let q := 4*termValue m e+1
  let s := Finset.range (termValue (length (reportRoots m J k)) e)
  let α := fun i => readGaussian (entry (reportRoots m J k) (num i)) e
  let leadingValue := readGaussian (leading m J k) e
  let top : ℂ := ⟨2,(j : ℝ)+1/2⟩
  let bottom : ℂ := ⟨2,-((j : ℝ)+1/2)⟩
  have ht : |top.im| ≤ (j : ℝ)+1/2 := by
    change |(j : ℝ)+1/2| ≤ (j : ℝ)+1/2
    rw [abs_of_nonneg (by positivity)]
  have hb : |bottom.im| ≤ (j : ℝ)+1/2 := by
    change |-((j : ℝ)+1/2)| ≤ (j : ℝ)+1/2
    rw [abs_neg,abs_of_nonneg (by positivity)]
  have hTop := QuarticTaylorDiskError.report_disk_inputs m J k e hm hk j le_rfl top rfl ht
  have hBottom := QuarticTaylorDiskError.report_disk_inputs m J k e hm hk j le_rfl bottom rfl hb
  exact select_horizontal_phi_from_disks s α leadingValue 0 q j (by dsimp [q]; omega) hJ (by simp)
    top bottom rfl rfl rfl rfl hTop.1 hBottom.1 hTop.2 hBottom.2

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OneSidedHorizontalContour
