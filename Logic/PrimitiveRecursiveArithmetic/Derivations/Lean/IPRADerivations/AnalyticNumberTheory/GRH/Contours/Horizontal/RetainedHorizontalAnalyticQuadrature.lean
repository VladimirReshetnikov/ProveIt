import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourEulerComparison

/-! # Analytic comparison with the literal horizontal quotient fold -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalAnalyticQuadrature

open_ipra
open DirichletCharacter
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardArithmetic (holds_le eval_mul eval_two)
open StandardGaussian (readGaussian)
open ComplexQuarticTableReading (imaginaryArgument)
open GeneratedExponentTables (block)
open NonprincipalExponentCoefficient (TableMatches)
open NonprincipalExponentTaylorSplit (roots leading status)
open RetainedTaylorRightEdgeSplitMargin (buffer)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedHorizontalContourFold (queryRows weightRows)
open RetainedRightContourRootSum (quotientFold)
open RetainedHorizontalContourPoleQuadrature (kernelCap kernelSlope horizontal_quotient_error)
open RetainedHorizontalContourEulerComparison (horizontalIntegral horizontalPoles horizontalLogDerivative
  retained_horizontal_comparison_of_clearance_payment)
open QuarticSplitLogDerivative (derivativeCap)
open QuarticTaylorApproximation (anchor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- If the Taylor approximation pays for the margin from the returned
root clearance, the same quotient fold approximates the analytic
integral. The total error is the sum of the analytic and mesh errors. -/
theorem horizontal_quotient_error_of_clearance_payment
    (p y h q ordinal J k S L a b A B : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S))
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    [NeZero (termValue q e)] (χ : DirichletCharacter ℂ (termValue q e)) (hχ : χ ≠ 1)
    (hrows : let T := entry (block q) ordinal
      0 < termValue (fstT T) e ∧ TableMatches (sndT T) q (fstT T) e χ)
    (hk : 2 ≤ termValue k e)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e) (ht : termValue a e ≠ termValue b e)
    (hc₀ : 1/32 ≤ (termValue L e : ℝ)/termValue S e)
    (htJ : |imaginaryArgument (termValue a e) (termValue b e) (termValue S e)| ≤ (termValue J e : ℝ)+8)
    (hex : let T := entry (block q) ordinal
      let R := roots (sndT T) q (fstT T) J k
      ∀ i < termValue (length R) e, (termValue A e : ℝ)/termValue B e ≤
        |imaginaryArgument (termValue a e) (termValue b e) (termValue S e)-
          (readGaussian (entry R (num i)) e).im|)
    (hpay : let T := entry (block q) ordinal
      let R := roots (sndT T) q (fstT T) J k
      (1/2 : ℝ)^(termValue k e) <
        ‖readGaussian (leading (sndT T) q (fstT T) J k) e‖*
          ((termValue A e : ℝ)/termValue B e)^(termValue (length R) e)) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let s := termValue S e
    let c := (termValue L e : ℝ)/s
    let t := imaginaryArgument (termValue a e) (termValue b e) s
    let N := termValue (rowCount S L) e
    let Y := termValue y e+termValue h e
    let η := (termValue A e : ℝ)/termValue B e
    let ε := (1/2 : ℝ)^(termValue k e)
    let μ := ‖readGaussian (leading (sndT T) q (fstT T) J k) e‖*η^(termValue (length R) e)-ε
    let W := weightRows p y h S L a b
    let V := queryRows J S L a b
    let P := (termValue (length R) e : ℝ)/η
    let C := kernelSlope (termValue y e) (termValue h e) t*P+
      kernelCap (termValue y e) (termValue h e) t*((termValue (length R) e : ℝ)/η^2)
    ‖horizontalIntegral (termValue y e) (termValue h e) c t (horizontalLogDerivative χ t)-
      readGaussian (quotientFold (buffer q ordinal J k) V W (rowCount S L)) e‖ ≤
      (2-c)*kernelCap (termValue y e) (termValue h e) t*
        (512*ε/μ+2*(derivativeCap (termValue q e) (termValue J e) : ℝ)*ε/μ^2)+
      (N : ℝ)*(C/(s : ℝ)^2+
        2*P*((Y : ℝ)^3+(termValue y e : ℝ)^3)/
          ((termValue h e : ℝ)*s*t^2*(2 : ℝ)^(termValue p e))) := by
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let t := imaginaryArgument (termValue a e) (termValue b e) (termValue S e)
  let c := (termValue L e : ℝ)/termValue S e
  let η := (termValue A e : ℝ)/termValue B e
  have hs' : 0 < termValue S e := (holds_le _ _ e).1 (naturalTerms_sound hS e valid)
  have ha' : 0 < termValue A e := (holds_le _ _ e).1 (naturalTerms_sound hA e valid)
  have hb' : 0 < termValue B e := (holds_le _ _ e).1 (naturalTerms_sound hB e valid)
  have hη : 0 < η := div_pos (by exact_mod_cast ha') (by exact_mod_cast hb')
  have hL' : termValue L e ≤ 2*termValue S e := by
    have h := (holds_le _ _ e).1 (naturalTerms_sound hL e valid)
    simpa only [eval_mul,eval_two] using h
  have hc₂ : c ≤ 2 := (div_le_iff₀ (Nat.cast_pos.2 hs')).2 (by exact_mod_cast hL')
  have ht₀ : t ≠ 0 := div_ne_zero (sub_ne_zero.2 (by exact_mod_cast ht)) (by positivity)
  have analytic := retained_horizontal_comparison_of_clearance_payment q ordinal J k e χ hχ hrows hk
    (termValue y e) (termValue h e) hy hh c t η hc₀ hc₂ ht₀ htJ hη hex hpay
  have mesh := horizontal_quotient_error p y h q ordinal J k S L a b A B e valid hS hL hA hB hs hy hh ht hex
  let poleIntegral := horizontalIntegral (termValue y e) (termValue h e) c t
    (horizontalPoles (Finset.range (termValue (length R) e))
      (fun i => readGaussian (entry R (num i)) e+(anchor (termValue J e) : ℂ)) t)
  dsimp only
  calc
    _ ≤ ‖horizontalIntegral (termValue y e) (termValue h e) c t (horizontalLogDerivative χ t)-
        poleIntegral‖+‖poleIntegral-readGaussian
        (quotientFold (buffer q ordinal J k) (queryRows J S L a b) (weightRows p y h S L a b) (rowCount S L)) e‖ :=
      by simpa only [dist_eq_norm] using dist_triangle _ poleIntegral _
    _ ≤ _ := add_le_add (by rw [norm_sub_rev]; exact analytic) mesh

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalAnalyticQuadrature
