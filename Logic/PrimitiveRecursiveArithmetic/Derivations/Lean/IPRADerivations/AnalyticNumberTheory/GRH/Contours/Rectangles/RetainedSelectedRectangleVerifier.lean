import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftContourQuadrature

/-! # The signed rectangle relation with all four quotient folds -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSelectedRectangleVerifier

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardArithmetic (holds_le eval_mul eval_pw eval_two)
open StandardGaussian (readGaussian)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (roots status)
open RetainedRectangleRootSelection (physicalRoot meshDenominator leftNumerator heightNumerator crossingCount)
open RetainedRectangleResidueSampling (residueFold)
open RetainedSelectedSignedContour (leftIntegral horizontalSample horizontalBudget selected_signed_fold_error)
open RetainedLeftContourQuadrature (selected_left_quotient_error)
open RetainedRightContourIntegration (errorNumerators)
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binaryLength binary_length_correct)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The signed readings of the four exact quotient folds and of the
crossed kernel sum, in the orientation of the report rectangle. -/
noncomputable def signedResidual (p y h q ordinal J k H S L U : PTm n) (e : Fin n → ℕ) : ℂ :=
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  readGaussian (horizontalSample p y h q ordinal J k S L zero U) e-
    readGaussian (horizontalSample p y h q ordinal J k S L U zero) e+
    readGaussian (RetainedRightContourIntegration.quotientSample p y h q ordinal J k S H U) e-
    readGaussian (RetainedLeftContourFold.quotientSample p y h q ordinal J k S L U) e-
    ((2 : ℂ)*Real.pi*Complex.I)*readGaussian (residueFold p y h J S L U R) e

/-- The mesh allowance and the numerator of the dyadic sampling allowance.
The latter accounts for the four kernel samplers and the crossed kernel sum. -/
noncomputable def errorBudgets (y h q ordinal J k H S L U A B : PTm n) (e : Fin n → ℕ) (t η : ℝ) : ℝ × ℝ :=
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let s := (termValue S e : ℝ)
  let u := (termValue U e : ℝ)
  let y₀ := termValue y e
  let h₀ := termValue h e
  let d := (termValue (length R) e : ℝ)
  let nH := (termValue (RetainedHorizontalContourGeometry.rowCount S L) e : ℝ)
  let ηH := (termValue A e : ℝ)/termValue B e
  let PH := d/ηH
  let P := d/η
  let cubics := ((y₀+h₀ : ℕ) : ℝ)^3+(y₀ : ℝ)^3
  let hSlope := fun v => RetainedHorizontalContourPoleQuadrature.kernelSlope y₀ h₀ v*PH+
    RetainedHorizontalContourPoleQuadrature.kernelCap y₀ h₀ v*(d/ηH^2)
  let leftSlope := RetainedLeftContourKernel.kernelSlope y₀ h₀*P+RetainedLeftContourKernel.kernelCap y₀ h₀*(d/η^2)
  let right := errorNumerators y h q ordinal J k H e
  let rCount := (termValue (crossingCount J S L U R) e : ℝ)
  (nH*(hSlope (-t)/s^2+hSlope t/s^2)+(2*t)*(right.1/s)+(2*u)*(leftSlope/s^2),
    nH*(2*PH*cubics/((h₀ : ℝ)*s*(-t)^2)+2*PH*cubics/((h₀ : ℝ)*s*t^2))+
      (2*t)*right.2+(2*u)*(8*cubics/((h₀ : ℝ)*s))*P+2*Real.pi*(rCount*(8*cubics/(h₀ : ℝ))))

/-- The original selected rectangle uses one shared mesh for all four
quotient folds. At the same precision `p`, the residual is bounded by
the mesh cost plus its separate dyadic sampling cost. -/
theorem selected_all_fold_error (p y h q ordinal J k H N M a b A B : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e)
    (hN : 0 < termValue N e) (hM : 0 < termValue M e) (hJ : 0 < termValue J e)
    (ha : termValue a e ≤ termValue N e) (hb : termValue b e ≤ termValue M e)
    (hWin : termValue J e+1 ≤ termValue H e) (η : ℝ) (hη : 0 < η)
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
    let S := meshDenominator N M
    let L := leftNumerator N M a
    let U := heightNumerator J N M b
    let t := OneSidedHorizontalMesh.height (termValue J e) (termValue M e) (termValue b e)
    let E := errorBudgets y h q ordinal J k H S L U A B e t η
    ‖signedResidual p y h q ordinal J k H S L U e‖ ≤ E.1+E.2/(2 : ℝ)^(termValue p e) := by
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let ids := Finset.range (termValue (length R) e)
  let α := fun i => physicalRoot (entry R (num i)) J e
  let c := OneSidedLeftMesh.abscissa (termValue N e) (termValue a e)
  let t := OneSidedHorizontalMesh.height (termValue J e) (termValue M e) (termValue b e)
  let S := meshDenominator N M
  let L := leftNumerator N M a
  let U := heightNumerator J N M b
  let Y := termValue y e+termValue h e
  let E := errorBudgets y h q ordinal J k H S L U A B e t η
  let sampleBottom := readGaussian (horizontalSample p y h q ordinal J k S L zero U) e
  let sampleTop := readGaussian (horizontalSample p y h q ordinal J k S L U zero) e
  let sampleRight := readGaussian (RetainedRightContourIntegration.quotientSample p y h q ordinal J k S H U) e
  let sampleLeft := readGaussian (RetainedLeftContourFold.quotientSample p y h q ordinal J k S L U) e
  let sampleResidue := readGaussian (residueFold p y h J S L U R) e
  let analyticLeft := leftIntegral (termValue y e) (termValue h e) ids α c t
  have left_ne (i : ℕ) (hi : i < termValue (length R) e) : (α i).re ≠ c := by
    intro he
    have bound := hLeft i hi
    change η ≤ |(α i).re-c| at bound
    rw [he,sub_self,abs_zero] at bound
    exact (not_le_of_gt hη) bound
  have signed := selected_signed_fold_error p y h q ordinal J k H N M a b A B e valid hq ho hH hk hA hB hs
    hy hh hN hM hJ ha hb hWin left_ne hHorizontal
  have lerr := selected_left_quotient_error p y h q ordinal J k H N M a b e valid hq ho hH hk hs
    hy hh hN hM ha η hη hLeft
  let F := sampleBottom-sampleTop+sampleRight
  let K := ((2 : ℂ)*Real.pi*Complex.I)*sampleResidue
  let rerr := (termValue (crossingCount J S L U R) e : ℝ)*
    (8*((Y : ℝ)^3+(termValue y e : ℝ)^3)/((termValue h e : ℝ)*(2 : ℝ)^(termValue p e)))
  let C := errorNumerators y h q ordinal J k H e
  let other := horizontalBudget p y h S L A B R e (-t)+horizontalBudget p y h S L A B R e t+
    (2*t)*(C.1/(termValue S e : ℝ)+C.2/(2 : ℝ)^(termValue p e))+2*Real.pi*rerr
  have hsum : ‖F-sampleLeft-K‖ ≤ other+RetainedLeftContourQuadrature.errorBudget p y h S U R e η := by
    rw [show F-sampleLeft-K = (F-analyticLeft-K)+(analyticLeft-sampleLeft) by ring]
    exact (norm_add_le _ _).trans (add_le_add signed lerr)
  change ‖F-sampleLeft-K‖ ≤ E.1+E.2/(2 : ℝ)^(termValue p e)
  refine hsum.trans_eq ?_
  simp only [other,horizontalBudget,RetainedLeftContourQuadrature.errorBudget,errorBudgets,E,rerr,Y,C,
    div_eq_mul_inv,mul_inv_rev]
  ring

/-- The same phase precision is used for every edge and every residue.
`majorant` is an integer upper certificate for the sampling numerator. -/
def samplingPrecision (v majorant : PTm n) : PTm n := v+binaryLength majorant

/-- The object precision clock pays a supplied integer sampling numerator. -/
theorem sampling_precision_power (v majorant : PTm n) :
    Γ ⊢[PRAAx] le (majorant*pw two v) (pw two (samplingPrecision v majorant)) := by
  have bound : Γ ⊢[PRAAx] le majorant (pw two (binaryLength majorant)) :=
    (binary_length_correct majorant).andE₁
  exact le_congr (mul_comm _ _) (pw_add two v (binaryLength majorant)).eqSymm
    (mul_le_mul_left (pw two v) bound)

/-- A precision reserve of `v` gives the additional requested dyadic
accuracy independently of the mesh allowance. -/
theorem sampling_precision_paid (v majorant : PTm n) (e : Fin n → ℕ) (C : ℝ)
    (hC : C ≤ termValue majorant e) :
    C/(2 : ℝ)^(termValue (samplingPrecision v majorant) e) ≤ 1/(2 : ℝ)^(termValue v e) := by
  have sound := naturalTerms_sound (sampling_precision_power (Γ := []) v majorant) e (by simp)
  have exactNatural : termValue majorant e*2^(termValue v e) ≤
      2^(termValue (samplingPrecision v majorant) e) := by
    simpa only [holds_le,eval_mul,eval_pw,eval_two] using sound
  have exactReal : (termValue majorant e : ℝ)*(2 : ℝ)^(termValue v e) ≤
      (2 : ℝ)^(termValue (samplingPrecision v majorant) e) := by exact_mod_cast exactNatural
  rw [div_le_div_iff₀ (by positivity) (by positivity),_root_.one_mul]
  exact (mul_le_mul_of_nonneg_right hC (by positivity)).trans exactReal

/-- A standard-model numeral choice for the integer upper certificate. -/
theorem sampling_precision_paid_ceil (v : PTm n) (e : Fin n → ℕ) (C : ℝ) :
    C/(2 : ℝ)^(termValue (samplingPrecision v (num ⌈C⌉₊)) e) ≤ 1/(2 : ℝ)^(termValue v e) :=
  sampling_precision_paid v (num ⌈C⌉₊) e C (by
    rw [StandardGaussianFiniteFolds.eval_numeral]
    exact Nat.le_ceil C)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSelectedRectangleVerifier
