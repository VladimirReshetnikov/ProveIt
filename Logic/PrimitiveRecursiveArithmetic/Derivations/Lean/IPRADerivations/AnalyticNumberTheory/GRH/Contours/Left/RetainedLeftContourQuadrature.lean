import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftContourFold
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedSelectedSignedContour

/-! # Error for the exact upward left-edge quotient fold -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftContourQuadrature

open Set MeasureTheory
open OneSidedHorizontalError (smoothingKernel)
open RetainedLeftContourKernel (kernelCap kernelSlope kernel_cap kernel_change rowWeight row_weight_error)
open RetainedLeftContourFold (leftPoleSum quotientSample read_left_quotient mesh_point_eq)
open RetainedRightContourQuadrature (windowNode equal_mesh_error)
open RetainedRightContourPoleQuadrature (poleSum pole_sum_cap pole_sum_change mul_difference)
open RetainedSelectedSignedContour (leftIntegral)
open RetainedRectangleRootSelection (physicalRoot meshDenominator leftNumerator heightNumerator read_selected_mesh)
open OneSidedPerronInversion (eulerPoint)
open scoped BigOperators Interval

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (eval_numeral)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (roots status)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Mesh and phase allowance for the original upward left sampler. -/
noncomputable def errorBudget (p y h S U R : PTm n) (e : Fin n → ℕ) (η : ℝ) : ℝ :=
  let s := termValue S e
  let u := termValue U e
  let y₀ := termValue y e
  let h₀ := termValue h e
  let d := termValue (length R) e
  let Y := y₀+h₀
  let B := (d : ℝ)/η
  let C := kernelSlope y₀ h₀*B+kernelCap y₀ h₀*((d : ℝ)/η^2)
  (2*(u : ℝ))*(C/(s : ℝ)^2+
    (8*((Y : ℝ)^3+(y₀ : ℝ)^3)/((h₀ : ℝ)*s*(2 : ℝ)^(termValue p e)))*B)

private theorem shifted_poles (R J : PTm n) (e : Fin n → ℕ) (c t : ℝ) :
    leftPoleSum R J e c t = poleSum (Finset.range (termValue (length R) e))
      (fun i => physicalRoot (entry R (num i)) J e+((2-c : ℝ) : ℂ)) t := by
  unfold leftPoleSum poleSum
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Complex.ext
  · simp only [OneSidedPerronInversion.eulerPoint_re,Complex.add_re,Complex.sub_re,Complex.ofReal_re]
    ring
  · simp only [OneSidedPerronInversion.eulerPoint_im,Complex.add_im,Complex.sub_im,Complex.ofReal_im,
      _root_.add_zero]

/-- Error of the literal left quotient readback relative to the same
upward integral that occurs in the signed rectangle relation. -/
theorem left_quotient_error (p y h q ordinal J k S L U H : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e) (hS : 0 < termValue S e)
    (hc : (termValue L e : ℝ)/termValue S e ∈ Icc (1/4 : ℝ) 1)
    (η : ℝ) (hη : 0 < η)
    (hclear : let T := entry (block q) ordinal
      let R := roots (sndT T) q (fstT T) J k
      ∀ i < termValue (length R) e,
        η ≤ |(physicalRoot (entry R (num i)) J e).re-(termValue L e : ℝ)/termValue S e|) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let ids := Finset.range (termValue (length R) e)
    let α := fun i => physicalRoot (entry R (num i)) J e
    let c := (termValue L e : ℝ)/termValue S e
    let height := (termValue U e : ℝ)/termValue S e
    ‖leftIntegral (termValue y e) (termValue h e) ids α c height-
      readGaussian (quotientSample p y h q ordinal J k S L U) e‖ ≤ errorBudget p y h S U R e η := by
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let s := termValue S e
  let u := termValue U e
  let c := (termValue L e : ℝ)/s
  let height := (u : ℝ)/s
  let ids := Finset.range (termValue (length R) e)
  let α := fun i => physicalRoot (entry R (num i)) J e
  let β := fun i => α i+((2-c : ℝ) : ℂ)
  let y₀ := termValue y e
  let h₀ := termValue h e
  let Y := y₀+h₀
  let g := leftPoleSum R J e c
  let K := fun t => smoothingKernel y₀ Y h₀ ⟨c,t⟩
  let F := fun t => Complex.I*K t*g t
  let d := termValue (length R) e
  let B := (d : ℝ)/η
  let C := kernelSlope y₀ h₀*B+kernelCap y₀ h₀*((d : ℝ)/η^2)
  let E := 8*((Y : ℝ)^3+(y₀ : ℝ)^3)/((h₀ : ℝ)*s*(2 : ℝ)^(termValue p e))
  let δ : ℝ := 1/s
  let node := windowNode s u
  have hSr : (0 : ℝ) < s := Nat.cast_pos.2 hS
  have hc₂ : c ≤ 2 := hc.2.trans (by norm_num)
  have hL : termValue L e ≤ 2*termValue S e := by
    have bound := (div_le_iff₀ hSr).1 hc₂
    exact_mod_cast bound
  have no_pole (t : ℝ) (i : ℕ) (hi : i ∈ ids) : η ≤ ‖eulerPoint t-β i‖ := by
    have coord : (eulerPoint t-β i).re = c-(α i).re := by
      simp only [OneSidedPerronInversion.eulerPoint_re,β,Complex.add_re,Complex.sub_re,Complex.ofReal_re]
      ring
    have bound := Complex.abs_re_le_norm (eulerPoint t-β i)
    rw [coord,abs_sub_comm] at bound
    exact (hclear i (Finset.mem_range.1 hi)).trans bound
  have amp (t : ℝ) : ‖g t‖ ≤ B := by
    rw [show g t = poleSum ids β t from shifted_poles R J e c t]
    simpa only [ids,d,B,Finset.card_range] using pole_sum_cap ids β η t hη (no_pole t)
  have slope (t v : ℝ) : ‖g t-g v‖ ≤ ((d : ℝ)/η^2)*|t-v| := by
    rw [show g t = poleSum ids β t from shifted_poles R J e c t,
      show g v = poleSum ids β v from shifted_poles R J e c v]
    simpa only [ids,d,Finset.card_range] using pole_sum_change ids β η t v hη (no_pole t) (no_pole v)
  have hB : 0 ≤ B := div_nonneg (Nat.cast_nonneg _) hη.le
  have hK : 0 ≤ kernelCap y₀ h₀ := by unfold kernelCap; positivity
  have hKS : 0 ≤ kernelSlope y₀ h₀ := by unfold kernelSlope; exact mul_nonneg (by norm_num) hK
  have hC : 0 ≤ C := add_nonneg (mul_nonneg hKS hB) (mul_nonneg hK (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
  have lip (t v : ℝ) : ‖F t-F v‖ ≤ C*|t-v| := by
    have kcap : ‖K v‖ ≤ kernelCap y₀ h₀ := kernel_cap y₀ h₀ hy hh ⟨c,v⟩ (by linarith [hc.1]) hc₂
    have klip : ‖K t-K v‖ ≤ kernelSlope y₀ h₀*|t-v| := kernel_change y₀ h₀ hy hh c t v hc
    change ‖Complex.I*K t*g t-Complex.I*K v*g v‖ ≤ _
    rw [_root_.mul_assoc,_root_.mul_assoc,← mul_sub,norm_mul,Complex.norm_I,_root_.one_mul]
    refine (mul_difference _ _ _ _).trans ?_
    exact (add_le_add (mul_le_mul klip (amp t) (norm_nonneg _) (mul_nonneg hKS (abs_nonneg _)))
      (mul_le_mul kcap (slope t v) (norm_nonneg _) hK)).trans_eq (by dsimp only [C]; ring)
  have cont : ContinuousOn F (Icc (-height) height) := by
    apply (show LipschitzOnWith ⟨C,hC⟩ F (Icc (-height) height) from ?_).continuousOn
    exact lipschitzOnWith_iff_dist_le_mul.2 (fun t _ v _ => by
      change dist (F t) (F v) ≤ C*dist t v
      simpa only [dist_eq_norm,Real.norm_eq_abs] using lip t v)
  have last : -height+((2*u : ℕ) : ℝ)*δ = height := by
    simp only [height,δ,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have node_eq (j : ℕ) : -height+(j : ℝ)*δ = node j := by
    dsimp only [height,δ,node,windowNode]
    ring
  have mesh := equal_mesh_error F (-height) δ C (2*u) (by positivity) (by rw [last]; exact cont)
    (fun t _ v _ => lip t v) hC
  rw [last] at mesh
  simp_rw [node_eq] at mesh
  let ideal := ∑ j ∈ Finset.range (2*u), (δ : ℂ)*F (node j)
  let sampled := ∑ j ∈ Finset.range (2*u), readGaussian (rowWeight p y h S L U (num j)) e*g (node j)
  have herr (j : ℕ) : ‖(Complex.I/(s : ℂ))*K (node j)-readGaussian (rowWeight p y h S L U (num j)) e‖ ≤ E := by
    have err := row_weight_error p y h S L U (num j) e hy hh hS hL hc.1
    simpa only [eval_numeral,mesh_point_eq,E,K,node,s,u,c,Y,y₀,h₀] using err
  have sampleErr : ‖ideal-sampled‖ ≤ ((2*u : ℕ) : ℝ)*E*B := by
    dsimp only [ideal,sampled]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.range (2*u), E*B := by
        refine Finset.sum_le_sum fun j _ => ?_
        have mulEq : (δ : ℂ)*F (node j)-readGaussian (rowWeight p y h S L U (num j)) e*g (node j) =
            ((Complex.I/(s : ℂ))*K (node j)-readGaussian (rowWeight p y h S L U (num j)) e)*g (node j) := by
          simp only [F,δ,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast]
          ring
        rw [mulEq,norm_mul]
        exact mul_le_mul (herr j) (amp _) (norm_nonneg _) (by dsimp only [E]; positivity)
      _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
  have separated (i : ℕ) (hi : i < d) : (α i).re ≠ c := by
    intro he
    have hp := hclear i hi
    change η ≤ |(α i).re-c| at hp
    rw [he,sub_self,abs_zero] at hp
    exact (not_le_of_gt hη) hp
  have read := read_left_quotient p y h q ordinal J k S L U H e valid hq ho hH hk hs hS separated
  change readGaussian (quotientSample p y h q ordinal J k S L U) e = sampled at read
  dsimp only
  rw [read]
  change ‖(∫ t in -height..height, F t)-sampled‖ ≤ _
  have triangle : ‖(∫ t in -height..height, F t)-sampled‖ ≤
      ‖(∫ t in -height..height, F t)-ideal‖+‖ideal-sampled‖ := by
    simpa only [dist_eq_norm] using dist_triangle (∫ t in -height..height, F t) ideal sampled
  exact (triangle.trans (add_le_add mesh sampleErr)).trans_eq (by
    simp only [errorBudget,s,u,d,Y,y₀,h₀,B,C,E,δ,Nat.cast_mul,Nat.cast_ofNat]
    ring)

/-- At the original selected report indices, use the common mesh of the
other three edges and keep their exact split root occurrences. -/
theorem selected_left_quotient_error (p y h q ordinal J k H N M a b : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hy : 0 < termValue y e) (hh : 0 < termValue h e) (hN : 0 < termValue N e) (hM : 0 < termValue M e)
    (ha : termValue a e ≤ termValue N e) (η : ℝ) (hη : 0 < η)
    (hclear : let T := entry (block q) ordinal
      let R := roots (sndT T) q (fstT T) J k
      ∀ i < termValue (length R) e, η ≤
        |(physicalRoot (entry R (num i)) J e).re-OneSidedLeftMesh.abscissa (termValue N e) (termValue a e)|) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let ids := Finset.range (termValue (length R) e)
    let α := fun i => physicalRoot (entry R (num i)) J e
    let c := OneSidedLeftMesh.abscissa (termValue N e) (termValue a e)
    let t := OneSidedHorizontalMesh.height (termValue J e) (termValue M e) (termValue b e)
    let S := meshDenominator N M
    let L := leftNumerator N M a
    let U := heightNumerator J N M b
    ‖leftIntegral (termValue y e) (termValue h e) ids α c t-
      readGaussian (quotientSample p y h q ordinal J k S L U) e‖ ≤ errorBudget p y h S U R e η := by
  obtain ⟨hS,left,height⟩ := read_selected_mesh J N M a b e hN hM
  have hc : (termValue (leftNumerator N M a) e : ℝ)/termValue (meshDenominator N M) e ∈ Icc (1/4 : ℝ) 1 := by
    rw [left]
    have h := OneSidedLeftMesh.abscissa_mem hN ha
    exact ⟨h.1,h.2.trans (by norm_num)⟩
  have err := left_quotient_error p y h q ordinal J k (meshDenominator N M) (leftNumerator N M a)
    (heightNumerator J N M b) H e valid hq ho hH hk hs hy hh hS hc η hη (by simpa only [left] using hclear)
  simpa only [left,height] using err

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftContourQuadrature
