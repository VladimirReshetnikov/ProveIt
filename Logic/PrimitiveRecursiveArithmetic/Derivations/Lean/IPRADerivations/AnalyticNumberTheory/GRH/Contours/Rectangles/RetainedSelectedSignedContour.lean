import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectangleResidueSampling
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourEulerComparison
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourIntegration
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorContourResidues

/-! # Signed assembly of the returned-root quadrature on the selected rectangle -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSelectedSignedContour

open Complex MeasureTheory Set
open OneSidedRectangleIntegral (EdgesIntegrable boundary boundary_subset region rectIntegral
  edgesIntegrable_of_continuousOn_boundary rectIntegral_sum)
open OneSidedRectangleResidues (crossed weighted_pole)
open QuarticTaylorContourResidues (smoothingKernel_right)
open OneSidedHorizontalError (smoothingKernel)
open RetainedHorizontalContourEulerComparison (horizontalIntegral horizontalPoles)
open scoped Interval BigOperators

/-- The upward integral on the report's left side. Its negative enters
counterclockwise orientation. -/
noncomputable def leftIntegral (y h : ℕ) (s : Finset ℕ) (α : ℕ → ℂ) (c T : ℝ) : ℂ :=
  ∫ t in -T..T, Complex.I*smoothingKernel y (y+h : ℕ) h ⟨c,t⟩*
    (∑ i ∈ s, ((⟨c,t⟩ : ℂ)-α i)⁻¹)

/-- The signed identity expressed using positive root poles, in the same
sign convention as the stored quadratures. -/
private theorem weighted_roots_rectangle (s : Finset ℕ) (α : ℕ → ℂ) (c T : ℝ) (y h : ℕ)
    (hc : (1 : ℝ)/4 ≤ c) (hc₂ : c ≤ 2) (hT : 0 ≤ T) (hy : 0 < y) (hh : 0 < h)
    (clearance : ∀ i ∈ s, α i ∉ boundary c 2 (-T) T) :
    let K := smoothingKernel y (y+h : ℕ) h
    rectIntegral (fun z => K z*(∑ i ∈ s, (z-α i)⁻¹)) c 2 (-T) T =
      ((2 : ℂ)*Real.pi*I)*(∑ i ∈ crossed s α c 2 (-T) T, K (α i)) := by
  classical
  let K := smoothingKernel y (y+h : ℕ) h
  let U := {z : ℂ | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hct : -T ≤ T := by linarith
  have hbox : region c 2 (-T) T ⊆ U := by
    intro z hz
    have hz₁ : c ≤ z.re := ((mem_reProdIm.1 hz).1).1
    exact (by norm_num : (0 : ℝ) < 1/4).trans_le (hc.trans hz₁)
  have hK : DifferentiableOn ℂ K U := smoothingKernel_right _ _ _
    (by exact_mod_cast hy) (by exact_mod_cast Nat.add_pos_left hy h) (by exact_mod_cast hh)
  have integrable (i : ℕ) (hi : i ∈ s) : EdgesIntegrable (fun z => K z*(z-α i)⁻¹) c 2 (-T) T := by
    apply edgesIntegrable_of_continuousOn_boundary hc₂ hct
    apply (hK.continuousOn.mono ((boundary_subset hc₂ hct).trans hbox)).mul
    refine (continuous_id.sub continuous_const).continuousOn.inv₀ ?_
    intro z hz
    refine sub_ne_zero.2 (fun he => clearance i hi ?_)
    change z = α i at he
    exact he ▸ hz
  change rectIntegral (fun z => K z*(∑ i ∈ s, (z-α i)⁻¹)) c 2 (-T) T = _
  simp only [Finset.mul_sum]
  rw [rectIntegral_sum s _ integrable]
  have hsum : (∑ i ∈ s, rectIntegral (fun z => K z*(z-α i)⁻¹) c 2 (-T) T) =
      ∑ i ∈ s, if α i ∈ region c 2 (-T) T then ((2 : ℂ)*Real.pi*I)*K (α i) else 0 :=
    Finset.sum_congr rfl fun i hi => weighted_pole hc₂ hct hU hbox hK (α i) (clearance i hi)
  rw [hsum,← Finset.sum_filter]
  rfl

private theorem cartesian (x t : ℝ) : (x : ℂ)+(t : ℂ)*Complex.I = ⟨x,t⟩ := by
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

/-- The error after substituting all three checked sampled edges and
the checked sampled residue into an exact signed relation. -/
private theorem signed_error (bottom top right left r sb st sr sk : ℂ) (eb et er ek : ℝ)
    (eq : bottom-top+right-left = ((2 : ℂ)*Real.pi*I)*r)
    (hb : ‖bottom-sb‖ ≤ eb) (ht : ‖top-st‖ ≤ et) (hr : ‖right-sr‖ ≤ er)
    (hk : ‖r-sk‖ ≤ ek) :
    ‖sb-st+sr-left-((2 : ℂ)*Real.pi*I)*sk‖ ≤ eb+et+er+2*Real.pi*ek := by
  have normC : ‖((2 : ℂ)*Real.pi*I)‖ = 2*Real.pi := by
    rw [norm_mul,norm_mul,Complex.norm_I,_root_.mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    norm_num
  rw [show sb-st+sr-left-((2 : ℂ)*Real.pi*I)*sk =
    -((bottom-sb)-(top-st)+(right-sr))+((2 : ℂ)*Real.pi*I)*(r-sk) by linear_combination eq]
  calc
    _ ≤ ‖(bottom-sb)-(top-st)+(right-sr)‖+‖((2 : ℂ)*Real.pi*I)*(r-sk)‖ := by
      simpa only [norm_neg] using norm_add_le (-((bottom-sb)-(top-st)+(right-sr))) _
    _ ≤ (‖(bottom-sb)-(top-st)‖+‖right-sr‖)+‖((2 : ℂ)*Real.pi*I)*(r-sk)‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ eb+et+er+2*Real.pi*ek := by
      rw [norm_mul,normC]
      exact add_le_add (add_le_add ((norm_sub_le _ _).trans (add_le_add hb ht)) hr)
        (mul_le_mul_of_nonneg_left hk (by positivity))

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardArithmetic (holds_le eval_mul eval_two eval_zero)
open StandardGaussian (readGaussian)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (roots leading status)
open RetainedTaylorRightEdgeSplitMargin (buffer)
open RetainedRightContourRootSum (quotientFold)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedHorizontalContourFold (queryRows weightRows)
open RetainedRectangleRootSelection (physicalRoot meshDenominator leftNumerator heightNumerator read_selected_mesh crossingCount)
open RetainedRectangleResidueSampling (residueFold selected_residue_fold_error)
open RetainedRightContourContinuousMargin (split_root_clearance)
open RetainedRightContourFoldReading (retainedPoleSum)
open RetainedRightContourPoleQuadrature (poleSum)
open RetainedRightContourIntegration (rightIntegral quotientSample errorNumerators)
open RetainedHorizontalContourPoleQuadrature (kernelCap kernelSlope horizontal_quotient_error)
open ComplexQuarticTableReading (imaginaryArgument)
open OneSidedPerronInversion (eulerPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The checked quotient fold on one of the selected horizontal sides. -/
abbrev horizontalSample (p y h q ordinal J k S L a b : PTm n) : PTm n :=
  quotientFold (buffer q ordinal J k) (queryRows J S L a b) (weightRows p y h S L a b) (rowCount S L)

/-- The horizontal error for mesh denominators and the actual returned root count. -/
noncomputable def horizontalBudget (p y h S L A B R : PTm n) (e : Fin n → ℕ) (t : ℝ) : ℝ :=
  let s := termValue S e
  let N := termValue (rowCount S L) e
  let Y := termValue y e+termValue h e
  let η := (termValue A e : ℝ)/termValue B e
  let D := (termValue (length R) e : ℝ)
  let P := D/η
  let C := kernelSlope (termValue y e) (termValue h e) t*P+
    kernelCap (termValue y e) (termValue h e) t*(D/η^2)
  (N : ℝ)*(C/(s : ℝ)^2+
    2*P*((Y : ℝ)^3+(termValue y e : ℝ)^3)/((termValue h e : ℝ)*s*t^2*(2 : ℝ)^(termValue p e)))

private theorem horizontal_sample_error (p y h q ordinal J k S L a b A B : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e)
    (hS : Γ ⊢[PRAAx] le one S) (hL : Γ ⊢[PRAAx] le L (two*S))
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e) (ht : termValue a e ≠ termValue b e)
    (hex : let T := entry (block q) ordinal
      let R := roots (sndT T) q (fstT T) J k
      ∀ i < termValue (length R) e, (termValue A e : ℝ)/termValue B e ≤
        |imaginaryArgument (termValue a e) (termValue b e) (termValue S e)-
          (readGaussian (entry R (num i)) e).im|) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let ids := Finset.range (termValue (length R) e)
    let α := fun i => physicalRoot (entry R (num i)) J e
    let c := (termValue L e : ℝ)/termValue S e
    let t := imaginaryArgument (termValue a e) (termValue b e) (termValue S e)
    ‖horizontalIntegral (termValue y e) (termValue h e) c t (horizontalPoles ids α t)-
      readGaussian (horizontalSample p y h q ordinal J k S L a b) e‖ ≤
      horizontalBudget p y h S L A B R e t :=
  horizontal_quotient_error p y h q ordinal J k S L a b A B e valid hS hL hA hB hs hy hh ht hex

/-- Combine the actual bottom, top, right, and crossed-kernel folds at
one selected report rectangle. The upward left integral is retained as
an analytic term. Its boundary clearance and both horizontal height
clearances are the input certificates for the selected lines. -/
theorem selected_signed_fold_error (p y h q ordinal J k H N M a b A B : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e)
    (hN : 0 < termValue N e) (hM : 0 < termValue M e) (hJ : 0 < termValue J e)
    (ha : termValue a e ≤ termValue N e) (hb : termValue b e ≤ termValue M e)
    (hWin : termValue J e+1 ≤ termValue H e)
    (hLeft : let T := entry (block q) ordinal
      let R := roots (sndT T) q (fstT T) J k
      let c := OneSidedLeftMesh.abscissa (termValue N e) (termValue a e)
      ∀ i < termValue (length R) e, (physicalRoot (entry R (num i)) J e).re ≠ c)
    (hHorizontal : let T := entry (block q) ordinal
      let R := roots (sndT T) q (fstT T) J k
      let t := OneSidedHorizontalMesh.height (termValue J e) (termValue M e) (termValue b e)
      let η := (termValue A e : ℝ)/termValue B e
      ∀ i < termValue (length R) e, η ≤ |t-(readGaussian (entry R (num i)) e).im| ∧
        η ≤ |-t-(readGaussian (entry R (num i)) e).im|) :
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
    let C := errorNumerators y h q ordinal J k H e
    let rerr := (termValue (crossingCount J S L U R) e : ℝ)*
      (8*((Y : ℝ)^3+(termValue y e : ℝ)^3)/((termValue h e : ℝ)*(2 : ℝ)^(termValue p e)))
    let sampleBottom := readGaussian (horizontalSample p y h q ordinal J k S L zero U) e
    let sampleTop := readGaussian (horizontalSample p y h q ordinal J k S L U zero) e
    let sampleRight := readGaussian (quotientSample p y h q ordinal J k S H U) e
    let sampleResidue := readGaussian (residueFold p y h J S L U R) e
    ‖sampleBottom-sampleTop+sampleRight-leftIntegral (termValue y e) (termValue h e) ids α c t-
      ((2 : ℂ)*Real.pi*I)*sampleResidue‖ ≤
      horizontalBudget p y h S L A B R e (-t)+horizontalBudget p y h S L A B R e t+
      (2*t)*(C.1/(termValue S e : ℝ)+C.2/(2 : ℝ)^(termValue p e))+2*Real.pi*rerr := by
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let ids := Finset.range (termValue (length R) e)
  let α := fun i => physicalRoot (entry R (num i)) J e
  let c := OneSidedLeftMesh.abscissa (termValue N e) (termValue a e)
  let t := OneSidedHorizontalMesh.height (termValue J e) (termValue M e) (termValue b e)
  let S := meshDenominator N M
  let L := leftNumerator N M a
  let U := heightNumerator J N M b
  let η := (termValue A e : ℝ)/termValue B e
  let Y := termValue y e+termValue h e
  let K := smoothingKernel (termValue y e) Y (termValue h e)
  obtain ⟨hS,left,height⟩ := read_selected_mesh J N M a b e hN hM
  have hc := OneSidedLeftMesh.abscissa_mem hN ha
  have hc₂ : c ≤ 2 := hc.2.trans (by norm_num)
  have ht := OneSidedHorizontalMesh.height_mem (termValue J e : ℝ) hM hb
  have ht₀ : 0 < t := (Nat.cast_pos.2 hJ).trans_le ht.1
  have htH : t ≤ (termValue H e : ℝ) := ht.2.trans (by exact_mod_cast hWin)
  have hSr : (0 : ℝ) < termValue S e := Nat.cast_pos.2 hS
  have hU : 0 < termValue U e := by
    have hp : (0 : ℝ) < (termValue U e : ℝ)/termValue S e := height.symm ▸ ht₀
    exact_mod_cast (div_pos_iff.1 hp).resolve_right (fun h => (not_lt_of_ge hSr.le) h.2) |>.1
  have hL : termValue L e ≤ 2*termValue S e := by
    have h := (div_le_iff₀ hSr).1 (left.trans_le hc₂)
    exact_mod_cast h
  have hUW : termValue U e ≤ termValue S e*termValue H e := by
    have h := (div_le_iff₀ hSr).1 (height.trans_le htH)
    rw [_root_.mul_comm] at h
    exact_mod_cast h
  let Δ := le one S :: le L (two*S) :: le U (S*H) :: Γ
  have hval : ∀ φ ∈ Δ, naturalTerms.Holds φ e := by
    intro φ hm
    simp only [Δ,List.mem_cons] at hm
    rcases hm with rfl | rfl | rfl | mem
    · exact (holds_le _ _ e).2 hS
    · exact (holds_le _ _ e).2 (by simpa only [eval_mul,eval_two] using hL)
    · exact (holds_le _ _ e).2 (by simpa only [eval_mul] using hUW)
    · exact valid _ mem
  have hη : 0 < η := div_pos (Nat.cast_pos.2 ((holds_le _ _ e).1 (naturalTerms_sound hA e valid)))
    (Nat.cast_pos.2 ((holds_le _ _ e).1 (naturalTerms_sound hB e valid)))
  have top : imaginaryArgument (termValue U e) (termValue (zero : PTm n) e) (termValue S e) = t := by
    simpa only [imaginaryArgument,eval_zero,Nat.cast_zero,_root_.sub_zero] using height
  have bottom : imaginaryArgument (termValue (zero : PTm n) e) (termValue U e) (termValue S e) = -t := by
    simpa only [imaginaryArgument,eval_zero,Nat.cast_zero,_root_.zero_sub,neg_div] using congrArg Neg.neg height
  have htop : ∀ i < termValue (length R) e, η ≤
      |imaginaryArgument (termValue U e) (termValue (zero : PTm n) e) (termValue S e)-
        (readGaussian (entry R (num i)) e).im| := by
    rw [top]
    exact fun i hi => (hHorizontal i hi).1
  have hbottom : ∀ i < termValue (length R) e, η ≤
      |imaginaryArgument (termValue (zero : PTm n) e) (termValue U e) (termValue S e)-
        (readGaussian (entry R (num i)) e).im| := by
    rw [bottom]
    exact fun i hi => (hHorizontal i hi).2
  have hm : termValue U e ≠ termValue (zero : PTm n) e := by
    rw [eval_zero]; exact hU.ne'
  have eTop := horizontal_sample_error p y h q ordinal J k S L U zero A B e hval
    (Prf.hyp0 : Δ ⊢[PRAAx] le one S) Prf.hyp0.wk hA.wk.wk.wk hB.wk.wk.wk hs.wk.wk.wk hy hh hm htop
  have eBottom := horizontal_sample_error p y h q ordinal J k S L zero U A B e hval
    (Prf.hyp0 : Δ ⊢[PRAAx] le one S) Prf.hyp0.wk hA.wk.wk.wk hB.wk.wk.wk hs.wk.wk.wk hy hh hm.symm hbottom
  have eRight := RetainedRightContourIntegration.quotient_error p y h q ordinal J k S H U e hval
    hq.wk.wk.wk ho.wk.wk.wk (Prf.hyp0 : Δ ⊢[PRAAx] le one S) hH.wk.wk.wk hk.wk.wk.wk
    Prf.hyp0.wk.wk hs.wk.wk.wk hy hh
  have eResidue := selected_residue_fold_error p y h q ordinal J k N M a b e hy hh hN hM
  let bLead := readGaussian (leading (sndT T) q (fstT T) J k) e
  let cap : ℝ := 1+‖bLead‖+(2+termValue H e)+(∑ i ∈ ids, ‖α i‖)
  have cap_pos : 0 < cap := by
    have hLead : 0 ≤ ‖bLead‖ := norm_nonneg _
    have hsum : 0 ≤ ∑ i ∈ ids, ‖α i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hHeight : (0 : ℝ) ≤ termValue H e := Nat.cast_nonneg _
    dsimp only [cap]
    linarith only [hLead,hsum,hHeight]
  have hCap : 0 < 1/(8*cap^(ids.card+1)) := one_div_pos.2 (mul_pos (by norm_num) (pow_pos cap_pos _))
  have hRight (v : ℝ) (hv : v ∈ Icc (-t) t) (i : ℕ) (hi : i ∈ ids) : eulerPoint v ≠ α i := by
    have hvH : v ∈ Icc (-(termValue H e : ℝ)) (termValue H e) :=
      ⟨(neg_le_neg htH).trans hv.1,hv.2.trans htH⟩
    have clear : 1/(8*cap^(ids.card+1)) ≤ ‖eulerPoint v-α i‖ :=
      split_root_clearance q ordinal J k H e valid hq ho hH hk hs v hvH i hi
    intro he
    rw [he,sub_self,norm_zero] at clear
    exact (not_le_of_gt hCap) clear
  have euler_cartesian (v : ℝ) : eulerPoint v = ⟨2,v⟩ := by
    exact cartesian 2 v
  have no_boundary (i : ℕ) (hi : i ∈ ids) : α i ∉ boundary c 2 (-t) t := by
    intro hz
    have live : i < termValue (length R) e := Finset.mem_range.1 hi
    have him : (α i).im = (readGaussian (entry R (num i)) e).im :=
      by simp only [α,physicalRoot,Complex.add_im,Complex.natCast_im,_root_.add_zero]
    simp only [boundary,mem_union,mem_reProdIm,mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with ⟨_, hb | ht⟩ | ⟨hl | hr, hv⟩
    · have bound := (hHorizontal i live).2
      rw [← him,hb,sub_self,abs_zero] at bound
      exact (not_le_of_gt hη) bound
    · have bound := (hHorizontal i live).1
      rw [← him,ht,sub_self,abs_zero] at bound
      exact (not_le_of_gt hη) bound
    · exact hLeft i live hl
    · apply hRight (α i).im hv i hi
      rw [euler_cartesian]
      exact Complex.ext hr.symm rfl
  have exact_signed :
      horizontalIntegral (termValue y e) (termValue h e) c (-t) (horizontalPoles ids α (-t))-
      horizontalIntegral (termValue y e) (termValue h e) c t (horizontalPoles ids α t)+
      rightIntegral y h q ordinal J k e t-leftIntegral (termValue y e) (termValue h e) ids α c t =
      ((2 : ℂ)*Real.pi*I)*(∑ i ∈ crossed ids α c 2 (-t) t, K (α i)) := by
    have eq := weighted_roots_rectangle ids α c t (termValue y e) (termValue h e) hc.1 hc₂ ht₀.le hy hh no_boundary
    dsimp only at eq
    simpa only [rectIntegral,cartesian,horizontalIntegral,horizontalPoles,rightIntegral,leftIntegral,
      retainedPoleSum,poleSum,euler_cartesian,_root_.mul_assoc,intervalIntegral.integral_const_mul,α,physicalRoot,T,R,ids,K] using eq
  dsimp only at eBottom eTop eRight eResidue
  rw [left,bottom] at eBottom
  rw [left,top] at eTop
  rw [height] at eRight
  exact signed_error _ _ _ _ _ _ _ _ _ _ _ _ _ exact_signed eBottom eTop eRight eResidue

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSelectedSignedContour
