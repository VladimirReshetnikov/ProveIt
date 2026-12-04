import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourFoldReading

/-!
# Quantitative right-side integration of the exact quotient fold

Dyadic refinement keeps the returned split and the selected geometric
height fixed. The phase and mesh errors decrease together.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourIntegration

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardArithmetic (holds_le eval_mul eval_two eval_pw)
open StandardGaussian (readGaussian)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (roots status leading)
open RetainedRightContourRootSum (quotientFold queryRows weightRows)
open GaussianRationalSumSegments (segment)
open RetainedTaylorRightEdgeSplitMargin (buffer)
open RetainedRightContourFoldReading (retainedPoleSum read_retained_quotientFold)
open RetainedRightContourContinuousMargin (split_root_quadrature)
open OneSidedPerronInversion (eulerPoint)
open OneSidedHorizontalError (smoothingKernel)
open scoped Interval BigOperators Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact iPRA sample at a rational height, using all of its original
ordinate rows and the original phase program. -/
abbrev quotientSample (p y h q ordinal J k S H U : PTm n) : PTm n :=
  let a := monus (S*H) U
  let N := two*U
  quotientFold (buffer q ordinal J k) (segment (queryRows J S H) a N)
    (segment (weightRows p y h S H) a N) N

/-- The upward integral of the smoothing kernel times the exact retained
root logarithmic derivative on the selected right side. -/
noncomputable def rightIntegral (y h q ordinal J k : PTm n) (e : Fin n → ℕ) (height : ℝ) : ℂ :=
  let Y := termValue y e+termValue h e
  ∫ t in -height..height, Complex.I*smoothingKernel (termValue y e) Y (termValue h e) (eulerPoint t)*
    retainedPoleSum q ordinal J k e t

/-- Numerators of the mesh error and phase error per unit length. -/
noncomputable def errorNumerators (y h q ordinal J k H : PTm n) (e : Fin n → ℕ) : ℝ × ℝ :=
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let ids := Finset.range (termValue (length R) e)
  let a := QuarticTaylorApproximation.anchor (termValue J e)
  let α := fun i => readGaussian (entry R (num i)) e+(a : ℂ)
  let b := readGaussian (leading (sndT T) q (fstT T) J k) e
  let M : ℝ := 1+‖b‖+(2+termValue H e)+(∑ i ∈ ids, ‖α i‖)
  let η := 1/(8*M^(ids.card+1))
  let Y := termValue y e+termValue h e
  let B := (ids.card : ℝ)/η
  let L := (3*((Y : ℝ)^4+(termValue y e : ℝ)^4)/(termValue h e : ℝ))*B +
    (Y : ℝ)^2*((ids.card : ℝ)/η^2)
  (L, B*((Y : ℝ)^3+(termValue y e : ℝ)^3)/(6*(termValue h e : ℝ)))

/-- Quantitative error for the standard reading of the literal quotient
fold, with mesh and phase precision paid independently. -/
theorem quotient_error (p y h q ordinal J k S H U : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (num 550) k) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e) :
    let s := termValue S e
    let height := (termValue U e : ℝ)/s
    let C := errorNumerators y h q ordinal J k H e
    ‖rightIntegral y h q ordinal J k e height -
        readGaussian (quotientSample p y h q ordinal J k S H U) e‖ ≤
      (2*height)*(C.1/s + C.2/(2 : ℝ)^(termValue p e)) := by
  let s := termValue S e
  let u := termValue U e
  let C := errorNumerators y h q ordinal J k H e
  have hSn : 0 < s := (holds_le _ _ e).1 (naturalTerms_sound hS e valid)
  have hUn : u ≤ termValue S e*termValue H e := by
    have hu := (holds_le _ _ e).1 (naturalTerms_sound hU e valid)
    simpa only [eval_mul] using hu
  have href := read_retained_quotientFold p y h q ordinal J k S H U e valid hq ho hS hH hk hU hs
  change readGaussian (quotientSample p y h q ordinal J k S H U) e = _ at href
  change ‖rightIntegral y h q ordinal J k e ((u : ℝ)/s) -
    readGaussian (quotientSample p y h q ordinal J k S H U) e‖ ≤
      (2*((u : ℝ)/s))*(C.1/s + C.2/(2 : ℝ)^(termValue p e))
  rw [href]
  have accuracy := split_root_quadrature p y h q ordinal J k S H U e valid hq ho hH hk hs hy hh hSn hUn
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let ids := Finset.range (termValue (length R) e)
  let a := QuarticTaylorApproximation.anchor (termValue J e)
  let α := fun i => readGaussian (entry R (num i)) e+(a : ℂ)
  let b := readGaussian (leading (sndT T) q (fstT T) J k) e
  let M : ℝ := 1+‖b‖+(2+termValue H e)+(∑ i ∈ ids, ‖α i‖)
  let η := 1/(8*M^(ids.card+1))
  let Y := termValue y e+termValue h e
  let B := (ids.card : ℝ)/η
  have ha : ‖rightIntegral y h q ordinal J k e ((u : ℝ)/s) -
      RetainedRightContourQuadrature.sampledWindow p y h S H U e (retainedPoleSum q ordinal J k e)‖ ≤
    (2*(u : ℝ))*(C.1/(s : ℝ)^2+
        B*((Y : ℝ)^3+(termValue y e : ℝ)^3)/
          (6*(termValue h e : ℝ)*s*(2 : ℝ)^(termValue p e))) := accuracy
  refine ha.trans_eq ?_
  have hs₀ : (s : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hSn
  have hh₀ : (termValue h e : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hh
  have hC : C.2 = B*((Y : ℝ)^3+(termValue y e : ℝ)^3)/(6*(termValue h e : ℝ)) := rfl
  rw [hC]
  field_simp [hs₀,hh₀,show (2 : ℝ)^(termValue p e) ≠ 0 from pow_ne_zero _ (by norm_num)]

/-- Refine both the mesh and the phase precision by the same dyadic
clock. The geometric support and the returned split are unchanged. -/
theorem quotient_refinement_error (v y h q ordinal J k S H U : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (num 550) k) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e) :
    let D := pw two v
    let s := termValue S e
    let height := (termValue U e : ℝ)/s
    let C := errorNumerators y h q ordinal J k H e
    ‖rightIntegral y h q ordinal J k e height -
        readGaussian (quotientSample v y h q ordinal J k (D*S) H (D*U)) e‖ ≤
      ((2*height)*(C.1/s+C.2))/(2 : ℝ)^(termValue v e) := by
  let D := pw two v
  let s := termValue S e
  let u := termValue U e
  let C := errorNumerators y h q ordinal J k H e
  let scale := (2 : ℝ)^(termValue v e)
  have hD : Γ ⊢[PRAAx] le one D := GaussianCoefficientNameBounds.unit_positive v
  have hS' := GaussianRationalHorner.positive_product D S hD hS
  have hU' : Γ ⊢[PRAAx] le (D*U) ((D*S)*H) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left D hU)
  have err := quotient_error v y h q ordinal J k (D*S) H (D*U) e valid hq ho hS' hH hk hU' hs hy hh
  have sread : (termValue (D*S) e : ℝ) = scale*s := by
    simp only [D,scale,s,eval_mul,eval_pw,eval_two,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have uread : (termValue (D*U) e : ℝ) = scale*u := by
    simp only [D,scale,u,eval_mul,eval_pw,eval_two,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hd₀ : scale ≠ 0 := pow_ne_zero _ (by norm_num)
  have hheight : ((scale : ℝ)*u)/(scale*s) = (u : ℝ)/s := mul_div_mul_left _ _ hd₀
  change ‖rightIntegral y h q ordinal J k e ((termValue (D*U) e : ℝ)/termValue (D*S) e) -
    readGaussian (quotientSample v y h q ordinal J k (D*S) H (D*U)) e‖ ≤
    (2*((termValue (D*U) e : ℝ)/termValue (D*S) e))*(C.1/(termValue (D*S) e : ℝ)+C.2/scale) at err
  rw [sread,uread,hheight] at err
  refine err.trans_eq ?_
  have sn : 0 < s := (holds_le _ _ e).1 (naturalTerms_sound hS e valid)
  have hs₀ : (s : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt sn
  change (2*((u : ℝ)/s))*(C.1/(scale*s)+C.2/scale) = ((2*((u : ℝ)/s))*(C.1/s+C.2))/scale
  field_simp [hs₀,hd₀]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourIntegration
