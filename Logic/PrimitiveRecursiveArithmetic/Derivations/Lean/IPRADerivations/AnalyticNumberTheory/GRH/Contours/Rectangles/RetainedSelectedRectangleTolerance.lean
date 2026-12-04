import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedSelectedSamplingPayment

/-! # Paid tolerance on the same selected rectangle -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSelectedRectangleTolerance

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardArithmetic (eval_mul eval_pw eval_succ eval_two holds_le)
open StandardGaussian (readGaussian)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (roots status)
open RetainedRectangleRootSelection (physicalRoot meshDenominator leftNumerator heightNumerator read_selected_mesh)
open RetainedRectangleMeshCap (sizeBase)
open RetainedSelectedMeshPayment (meshNumerator)
open RetainedSelectedMeshSchedule (meshFactor refined_abscissa refined_selected_mesh_paid)
open RetainedSelectedRectangleVerifier (signedResidual errorBudgets samplingPrecision sampling_precision_paid selected_all_fold_error)
open RetainedSelectedSamplingPayment (samplingNumerator sampling_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The two independent dyadic reserves make the signed residual at
most `2^(-v)` on the original selected rectangle. Both choices are
primitive recursive in the retained split and input certificates. -/
theorem selected_residual_paid (v y h q ordinal J k H N M a b A B D : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e)
    (hN : 0 < termValue N e) (hM : 0 < termValue M e) (hD : 0 < termValue D e)
    (hJ : termValue (sizeBase y h) e ≤ termValue J e)
    (ha : termValue a e ≤ termValue N e) (hb : termValue b e ≤ termValue M e)
    (hWin : termValue J e+1 ≤ termValue H e)
    (η : ℝ) (hη : 0 < η) (hηD : 1/η ≤ (termValue D e : ℝ))
    (hLeft : let T := entry (block q) ordinal
      let R := roots (sndT T) q (fstT T) J k
      let c := OneSidedLeftMesh.abscissa (termValue N e) (termValue a e)
      ∀ i < termValue (length R) e, η ≤ |(physicalRoot (entry R (num i)) J e).re-c|)
    (hHorizontal : let T := entry (block q) ordinal
      let R := roots (sndT T) q (fstT T) J k
      let t := OneSidedHorizontalMesh.height (termValue J e) (termValue M e) (termValue b e)
      let ηH := (termValue A e : ℝ)/termValue B e
      ∀ i < termValue (length R) e, ηH ≤ |t-(readGaussian (entry R (num i)) e).im| ∧
        ηH ≤ |-t-(readGaussian (entry R (num i)) e).im|) :
    let w := succ v
    let F := meshFactor w (meshNumerator y h q ordinal J k H B D)
    let S := meshDenominator (F*N) M
    let L := leftNumerator (F*N) M (F*a)
    let U := heightNumerator J (F*N) M b
    let p := samplingPrecision w (samplingNumerator y h q ordinal J k H B D)
    ‖signedResidual p y h q ordinal J k H S L U e‖ ≤ 1/(2 : ℝ)^(termValue v e) := by
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let w := succ v
  let C := meshNumerator y h q ordinal J k H B D
  let F := meshFactor w C
  let S := meshDenominator (F*N) M
  let L := leftNumerator (F*N) M (F*a)
  let U := heightNumerator J (F*N) M b
  let P := samplingNumerator y h q ordinal J k H B D
  let p := samplingPrecision w P
  let t := OneSidedHorizontalMesh.height (termValue J e) (termValue M e) (termValue b e)
  let E := errorBudgets y h q ordinal J k H S L U A B e t η
  have hF : 0 < termValue F e := by
    simp only [F,meshFactor,eval_pw,eval_two]
    exact pow_pos (by decide) _
  have hFN : 0 < termValue (F*N) e := by rw [eval_mul]; exact Nat.mul_pos hF hN
  have hFa : termValue (F*a) e ≤ termValue (F*N) e := by
    rw [eval_mul,eval_mul]; exact Nat.mul_le_mul_left (termValue F e) ha
  have left : ∀ i < termValue (length R) e,
      η ≤ |(physicalRoot (entry R (num i)) J e).re-
        OneSidedLeftMesh.abscissa (termValue (F*N) e) (termValue (F*a) e)| := by
    rw [refined_abscissa w C N a e hN]
    exact hLeft
  have hA₀ := (holds_le _ _ e).1 (naturalTerms_sound hA e valid)
  have hB₀ := (holds_le _ _ e).1 (naturalTerms_sound hB e valid)
  have hJ₀ : 0 < termValue J e := by
    apply Nat.lt_of_lt_of_le _ hJ
    rw [sizeBase,eval_succ]
    exact Nat.succ_pos _
  have model := selected_all_fold_error p y h q ordinal J k H (F*N) M (F*a) b A B e valid hq ho hH hk
    hA hB hs hy hh hFN hM hJ₀ hFa hb hWin η hη left hHorizontal
  have mesh : E.1 ≤ 1/(2 : ℝ)^(termValue w e) :=
    refined_selected_mesh_paid w y h q ordinal J k H N M a b A B D e hh hN hM hA₀ hB₀ hD hJ hb η hη hηD
  obtain ⟨hS,_,height⟩ := read_selected_mesh J (F*N) M (F*a) b e hFN hM
  have ht := OneSidedHorizontalMesh.height_mem (termValue J e : ℝ) hM hb
  have hTLo : (termValue (sizeBase y h) e : ℝ) ≤ t := (Nat.cast_le.2 hJ).trans ht.1
  have phaseNumerator : E.2 ≤ (termValue P e : ℝ) :=
    sampling_bound y h q ordinal J k H S L U A B D e t η hh hS hA₀ hB₀ height.symm hTLo ht.2 hη hηD
  have phase : E.2/(2 : ℝ)^(termValue p e) ≤ 1/(2 : ℝ)^(termValue w e) :=
    sampling_precision_paid w P e E.2 phaseNumerator
  change ‖signedResidual p y h q ordinal J k H S L U e‖ ≤ _
  exact (model.trans (add_le_add mesh phase)).trans_eq (by dsimp only [w]; rw [eval_succ,pow_succ]; ring)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSelectedRectangleTolerance
