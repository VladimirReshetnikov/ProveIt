import IPRADerivations.AnalyticNumberTheory.GRH.QuarticTaylorDiskError

/-!
# Per-bin root counts for the actual quartic approximant

A unit bin meeting the original contour carries at most the report's
14d_j roots, counted with multiplicity by index in the returned table.
This bound applies to any sublist of that bin, including the crossed poles.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorResidueBins

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardGaussian (readGaussian)
open QuarticTaylorDiskProgram (reportRoots leading)
open QuarticTaylorDiskError (report_disk_inputs)
open QuarticTaylorReturnedFactors (reportPolynomial)
open OneSidedLocalMajorant (unit_bin_distance)
open OneSidedSplitPolynomial (contour_root_caps)

variable {n : ℕ}

/-- The actual translated table has at most `14d_j` crossed residues in
any of the original positive or negative unit bins. -/
theorem reported_bin_count (m J k : PTm n) (e : Fin n → ℕ)
    (hm : Nat.Prime (4*termValue m e+1)) (hk : 3 ≤ termValue k e)
    (j : ℕ) (hj : j ≤ termValue J e) (bottom : ℝ)
    (hheight : |bottom+1/2| ≤ (j : ℝ)+1/2) (picked : Finset ℕ)
    (hsub : picked ⊆ Finset.range (termValue (length (reportRoots m J k)) e))
    (hbin : ∀ i ∈ picked,
      let z := readGaussian (entry (reportRoots m J k) (num i)) e
      1/4 ≤ z.re ∧ z.re ≤ 2 ∧ bottom ≤ z.im ∧ z.im ≤ bottom+1) :
    (picked.card : ℝ) ≤ 14*Real.log (1600*((4*termValue m e+1 : ℕ) : ℝ)*(j+8)^2) := by
  let s := Finset.range (termValue (length (reportRoots m J k)) e)
  let α := fun i => readGaussian (entry (reportRoots m J k) (num i)) e
  let leadingValue := readGaussian (leading m J k) e
  let c : ℂ := ⟨2,bottom+1/2⟩
  obtain ⟨hupper,hlower⟩ := report_disk_inputs m J k e hm hk j hj c rfl hheight
  have hin (i : ℕ) (hi : i ∈ picked) : ‖c-α i‖ ≤ 117/64 := by
    obtain ⟨hl,hr,hb,ht⟩ := hbin i hi
    have him : |(α i).im-c.im| ≤ 1/2 := by
      change |(α i).im-(bottom+1/2)| ≤ 1/2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [norm_sub_rev]
    exact (unit_bin_distance (c := c) rfl hl hr him).trans (by norm_num)
  exact (contour_root_caps s ∅ picked α leadingValue c (4*termValue m e+1) j
    (Finset.empty_subset _) hsub (by simp) hin hupper hlower).2

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorResidueBins
