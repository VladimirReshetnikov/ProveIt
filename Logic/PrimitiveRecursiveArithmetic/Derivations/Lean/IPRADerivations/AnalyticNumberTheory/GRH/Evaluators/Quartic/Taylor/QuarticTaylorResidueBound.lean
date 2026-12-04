import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedKernelBins
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedRectangleResidues
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorResidueBins

/-!
# The weighted sum of the crossed quartic roots

Assign every crossed index to one signed height bin. The existing disk
root counts bound the cardinality of each fiber and retain multiplicities
because the finite set consists of the original root indices.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorResidueBound

open Set OneSidedRectangleIntegral OneSidedRectangleResidues OneSidedKernelBins
open QuarticTaylorContour (bins bottom weight)
open OneSidedHorizontalError (smoothingKernel)
open OneSidedLeftMesh (safetyRadius safetyRadius_pos)
open scoped BigOperators

/-- Absolute height and sign for one occurrence of a root. -/
noncomputable def rootBin (z : ℂ) : ℕ × Bool :=
  (⌊|z.im|⌋₊, decide (0 ≤ z.im))

theorem rootBin_lower_abs (z : ℂ) : ((rootBin z).1 : ℝ) ≤ |z.im| :=
  Nat.floor_le (abs_nonneg _)

theorem rootBin_mem_interval (z : ℂ) : z.im ∈ Icc (bottom (rootBin z)) (bottom (rootBin z)+1) := by
  have hlo := Nat.floor_le (abs_nonneg z.im)
  have hhi := (Nat.lt_floor_add_one |z.im|).le
  by_cases h : 0 ≤ z.im
  · rw [abs_of_nonneg h] at hlo hhi
    simpa [rootBin,bottom,h,abs_of_nonneg h] using And.intro hlo hhi
  · have hneg : z.im ≤ 0 := (_root_.lt_of_not_ge h).le
    rw [abs_of_nonpos hneg] at hlo hhi
    have hleft : -((⌊-z.im⌋₊ : ℕ) : ℝ)-1 ≤ z.im := by linarith
    have hright : z.im ≤ -((⌊-z.im⌋₊ : ℕ) : ℝ)-1+1 := by linarith
    simpa [rootBin,bottom,h,abs_of_nonpos hneg] using And.intro hleft hright

private theorem bottom_center (b : ℕ × Bool) : |bottom b+1/2| ≤ (b.1 : ℝ)+1/2 := by
  have hb : 0 ≤ (b.1 : ℝ) := Nat.cast_nonneg _
  unfold bottom
  split <;> exact abs_le.2 ⟨by linarith,by linarith⟩

private theorem weight_nonneg (H j : ℕ) : 0 ≤ weight H j := by
  unfold weight
  split
  · norm_num
  · split <;> positivity

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardGaussian (readGaussian)
open QuarticTaylorDiskProgram (reportRoots)
open QuarticTaylorResidueBins (reported_bin_count)

variable {n : ℕ}

/-- A unit-bin multiplicity bound pays for the sum of norms of the
crossed kernel values on the original signed rectangle. -/
theorem crossed_sum_norm_le_of_bin_count {ι : Type*} (ids : Finset ι) (α : ι → ℂ)
    (q J H L : ℕ)
    (hcounts : ∀ j ≤ J, ∀ a : ℝ, |a+1/2| ≤ (j : ℝ)+1/2 →
      ∀ picked : Finset ι, picked ⊆ ids →
        (∀ i ∈ picked, 1/4 ≤ (α i).re ∧ (α i).re ≤ 2 ∧
          a ≤ (α i).im ∧ (α i).im ≤ a+1) →
        (picked.card : ℝ) ≤ 14*Real.log (1600*(q : ℝ)*(j+8)^2))
    {y h σ T : ℝ} (hy : 100 ≤ y) (hh : 0 < h) (hsmall : h ≤ (11/10)*Real.sqrt y)
    (hH : y ≤ h*(H : ℝ)) (hL : 0 < L) (hdyadic : y ≤ (2 : ℝ)^L)
    (hσ : σ ∈ Icc (1/4 : ℝ) (3/8)) (hT : T ≤ (J : ℝ)+1)
    (hclear : ∀ i ∈ ids, safetyRadius ids.card < |T-(α i).im| ∧
       safetyRadius ids.card < |-T-(α i).im|)
    (hcut : ∀ i ∈ ids, σ ≤ (α i).re → (α i).re ≤ 2 → |(α i).im| ≤ T →
      (α i).re < ComplexQuarticBoxCover.left L) :
    let d := fun j : ℕ => Real.log (1600*(q : ℝ)*(j+8)^2)
    (∑ i ∈ crossed ids α σ 2 (-T) T, ‖smoothingKernel y (y+h) h (α i)‖) ≤
      ((9/8)*Real.sqrt y)*14*(∑ v ∈ bins J, weight H v.1*d v.1) := by
  classical
  let d := fun j : ℕ => Real.log (1600*(q : ℝ)*(j+8)^2)
  let C := crossed ids α σ 2 (-T) T
  let b := rootBin ∘ α
  let S := bins (J)
  let K := smoothingKernel y (y+h) h
  let M := (9/8)*Real.sqrt y
  have hroots (i : ι) (hi : i ∈ C) : i ∈ ids ∧ (α i) ∈ region σ 2 (-T) T := by
    exact Finset.mem_filter.1 hi
  have hheight (i : ι) (hi : i ∈ C) : |(α i).im| < T := by
    obtain ⟨hiS,hrect⟩ := hroots i hi
    have him := (Complex.mem_reProdIm.1 hrect).2
    obtain ⟨htop,hbottom⟩ := hclear i hiS
    have hη := safetyRadius_pos ids.card
    have ht : (α i).im ≠ T := by
      intro he
      rw [he,_root_.sub_self,abs_zero] at htop
      exact (_root_.not_lt_of_ge hη.le) htop
    have hb : -T ≠ (α i).im := by
      intro he
      rw [← he,_root_.sub_self,abs_zero] at hbottom
      exact (_root_.not_lt_of_ge hη.le) hbottom
    exact abs_lt.2 ⟨_root_.lt_of_le_of_ne him.1 hb,_root_.lt_of_le_of_ne him.2 ht⟩
  have hmaps : ∀ i ∈ C, b i ∈ S := by
    intro i hi
    have h : |(α i).im| < ((J+1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add,Nat.cast_one] using (hheight i hi).trans_le hT
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 ((Nat.floor_lt (abs_nonneg _)).2 h),
      Finset.mem_univ _⟩
  have hfiber (v : ℕ × Bool) (hv : v ∈ S) :
      (∑ i ∈ C with b i = v, ‖K (α i)‖) ≤ M*14*(weight H v.1*d v.1) := by
    let F := C.filter (fun i => b i = v)
    have hJ : v.1 ≤ J :=
      Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hv).1)
    have hsub : F ⊆ ids := fun i hi => (hroots i (Finset.mem_filter.1 hi).1).1
    have hshape (i : ι) (hi : i ∈ F) :
        1/4 ≤ (α i).re ∧ (α i).re ≤ 2 ∧ bottom v ≤ (α i).im ∧ (α i).im ≤ bottom v+1 := by
      obtain ⟨hiC,heq⟩ := Finset.mem_filter.1 hi
      have hre := (Complex.mem_reProdIm.1 (hroots i hiC).2).1
      have him := rootBin_mem_interval (α i)
      change rootBin (α i) = v at heq
      rw [heq] at him
      exact ⟨hσ.1.trans hre.1,hre.2,him.1,him.2⟩
    have hcard : (F.card : ℝ) ≤ 14*d v.1 :=
      hcounts v.1 hJ (bottom v) (bottom_center v) F hsub hshape
    have hpoint (i : ι) (hi : i ∈ F) : ‖K (α i)‖ ≤ M*weight H v.1 := by
      obtain ⟨hiC,heq⟩ := Finset.mem_filter.1 hi
      obtain ⟨hiS,hreg⟩ := hroots i hiC
      have hre := (Complex.mem_reProdIm.1 hreg).1
      have hcut' := hcut i hiS hre.1 hre.2 (hheight i hiC).le
      have hj := rootBin_lower_abs (α i)
      change rootBin (α i) = v at heq
      rw [heq] at hj
      exact norm_smoothingKernel_residue_bin H v.1 L hy hh hsmall hH hL hdyadic
        (hσ.1.trans hre.1) hcut'.le hj
    have hM : 0 ≤ M*weight H v.1 :=
      mul_nonneg (by dsimp [M]; positivity) (weight_nonneg _ _)
    calc
      _ ≤ ∑ _i ∈ F, M*weight H v.1 := Finset.sum_le_sum hpoint
      _ = M*weight H v.1*(F.card : ℝ) := by simp only [Finset.sum_const,nsmul_eq_mul]; ring
      _ ≤ M*weight H v.1*(14*d v.1) := mul_le_mul_of_nonneg_left hcard hM
      _ = _ := by ring
  change (∑ i ∈ C, ‖K (α i)‖) ≤ M*14*(∑ v ∈ S, weight H v.1*d v.1)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps,Finset.mul_sum]
  exact Finset.sum_le_sum hfiber

/-- The actual crossed residue sum obeys the original multiplicity budget
over both signed bins, at the same height and cutoff used by the contour. -/
theorem crossed_sum_norm_le (m J k : PTm n) (e : Fin n → ℕ) (H L : ℕ)
    (hm : Nat.Prime (4*termValue m e+1)) (hk : 3 ≤ termValue k e)
    {y h σ T : ℝ} (hy : 100 ≤ y) (hh : 0 < h) (hsmall : h ≤ (11/10)*Real.sqrt y)
    (hH : y ≤ h*(H : ℝ)) (hL : 0 < L) (hdyadic : y ≤ (2 : ℝ)^L)
    (hσ : σ ∈ Icc (1/4 : ℝ) (3/8)) (hT : T ≤ (termValue J e : ℝ)+1) :
    let R := reportRoots m J k
    let ids := Finset.range (termValue (length R) e)
    let α := fun i => readGaussian (entry R (num i)) e
    let d := fun j : ℕ => Real.log (1600*((4*termValue m e+1 : ℕ) : ℝ)*(j+8)^2)
    (∀ i ∈ ids, safetyRadius ids.card < |T-(α i).im| ∧
        safetyRadius ids.card < |-T-(α i).im|) →
    (∀ i ∈ ids, σ ≤ (α i).re → (α i).re ≤ 2 → |(α i).im| ≤ T →
      (α i).re < ComplexQuarticBoxCover.left L) →
    (∑ i ∈ crossed ids α σ 2 (-T) T, ‖smoothingKernel y (y+h) h (α i)‖) ≤
      ((9/8)*Real.sqrt y)*14*(∑ v ∈ bins (termValue J e), weight H v.1*d v.1) :=
  crossed_sum_norm_le_of_bin_count _ _ (4*termValue m e+1) (termValue J e) H L
    (reported_bin_count m J k e hm hk) hy hh hsmall hH hL hdyadic hσ hT

/-- The same charge bounds the norm of the signed residue sum. -/
theorem norm_crossed_sum_le (m J k : PTm n) (e : Fin n → ℕ) (H L : ℕ)
    (hm : Nat.Prime (4*termValue m e+1)) (hk : 3 ≤ termValue k e)
    {y h σ T : ℝ} (hy : 100 ≤ y) (hh : 0 < h) (hsmall : h ≤ (11/10)*Real.sqrt y)
    (hH : y ≤ h*(H : ℝ)) (hL : 0 < L) (hdyadic : y ≤ (2 : ℝ)^L)
    (hσ : σ ∈ Icc (1/4 : ℝ) (3/8)) (hT : T ≤ (termValue J e : ℝ)+1) :
    let R := reportRoots m J k
    let ids := Finset.range (termValue (length R) e)
    let α := fun i => readGaussian (entry R (num i)) e
    let d := fun j : ℕ => Real.log (1600*((4*termValue m e+1 : ℕ) : ℝ)*(j+8)^2)
    (∀ i ∈ ids, safetyRadius ids.card < |T-(α i).im| ∧
        safetyRadius ids.card < |-T-(α i).im|) →
    (∀ i ∈ ids, σ ≤ (α i).re → (α i).re ≤ 2 → |(α i).im| ≤ T →
      (α i).re < ComplexQuarticBoxCover.left L) →
    ‖∑ i ∈ crossed ids α σ 2 (-T) T, smoothingKernel y (y+h) h (α i)‖ ≤
      ((9/8)*Real.sqrt y)*14*(∑ v ∈ bins (termValue J e), weight H v.1*d v.1) := by
  dsimp only
  intro hclear hcut
  exact (norm_sum_le _ _).trans
    (crossed_sum_norm_le m J k e H L hm hk hy hh hsmall hH hL hdyadic hσ hT hclear hcut)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorResidueBound
