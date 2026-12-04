import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalRootSeparation
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Bounds.PrincipalNearbyAnalyticMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorNearbyDiskError

/-! Standard-model transfer of the original analytic zero exclusion
to the exact polynomial returned at the original report stage. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalAnalyticClearance

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open StandardArithmetic (eval_add eval_mul eval_monus eval_succ holds_le)
open StandardGaussian (readGaussian readInteger_nat)
open StandardGaussianFiniteFolds (read_evaluate eval_numeral read_eq_of_value_eq read_qzero)
open StandardGaussianCoefficientError (read_rationalLE_iff read_qsub)
open QuadraticRightBoxGrid (centeredVertex read_centeredVertex read_normSquare read_normalize)
open QuarticTaylorApproximation (anchor anchor_ge)
open QuarticTaylorCoefficientReading (eval_anchor)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (evaluate qzero subst_evaluate subst_qzero)
open GaussianRationalMetric (bounded distanceBounded squaredTolerance subst_qsub subst_bounded)
open CountedDiskPrincipalBoundaryGeometry (chart_query_radius)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open CountedDiskRetainedTaylorChart (chartPoint)
open CountedDiskPrincipalRootSeparation
  (report_nearby_query nearby_in_report_coordinates_sharp nonvanishingNearby selected_guard)
open CountedDiskPrincipalSelectedFactors (selectedRoots)
open CountedDiskRationalBlaschkeProduct (rootGuard)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CountedDiskPrincipalSplitChart (reference reference_value reportSplitStage)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedGridResolutionTerm (resolutionT read_resolutionT read_precisionExponentT)
open PrincipalTaylorPrescribedBudget (prescribedStage prescribed_stage_eq)
open PrincipalRightGridFormula (firstT denominatorT read_firstT read_denominatorT)
open PrincipalRightBoxGrid (vertex denominator meshBase)
open PrincipalNearbyAnalyticMargin (nearbyExponent principal_margin)
open PrincipalTaylorNearbyDiskError (nearbyRadius report_error)
open PrincipalTaylorSplit (status reportPolynomial reportPolynomial_eval read_returned_status)
open WiderBoxMargin (InWiderBox majorant)
open WiderBoxCountedMargin (precisionExponent resolution_pos)
open ComplexQuarticBoxCover (InBox)
open scoped Fm
open DirichletCharacter

variable {n : ℕ}

private theorem read_split_stage (q J L : PTm n) (e : Fin n → ℕ) :
    termValue (reportSplitStage q J L) e =
      precisionExponent (termValue q e) (termValue L e) (termValue J e+8)+3 := by
  have hpos : ([] : List (Fm PTm n)) ⊢[PRAAx] le one (prescribedStage q J L) :=
    le_trans Common.one_le_two (le_add_right two _)
  have eq : ([] : List (Fm PTm n)) ⊢[PRAAx] succ (reportSplitStage q J L) ≐ prescribedStage q J L :=
    (Common.pos_of_one_le hpos).eqSymm
  have hv := StandardArithmetic.eval_eq e (eq.eqTrans (prescribed_stage_eq q J L))
  rw [eval_succ,eval_add,eval_numeral] at hv
  change termValue (reportSplitStage q J L) e+1 =
    termValue (CountedGridResolutionTerm.precisionExponentT q L (J+num 8)) e+4 at hv
  rw [read_precisionExponentT,eval_add,eval_numeral] at hv
  omega

theorem stronger_than_nearby_exponent (q J L : PTm n) (e : Fin n → ℕ) (hL : 0 < termValue L e) :
    nearbyExponent (termValue q e) (termValue L e) (termValue J e+8) <
      2*termValue (reportSplitStage q J L) e+1 := by
  let q' := termValue q e
  let L' := termValue L e
  let H := termValue J e+8
  let β := Nat.clog 2 (2*majorant q' H)
  let γ := Nat.clog 2 (128*L')
  have hγ : 3 ≤ γ := Nat.succ_le_of_lt
    ((Nat.lt_clog_iff_pow_lt (by decide : 1 < (2 : ℕ))).2 (by change 4 < 128*L'; omega))
  have step : 13+11*(γ+4) ≤ 2*(13+11*γ) := by omega
  rw [read_split_stage]
  change β*(13+11*(γ+4)) < 2*(β*(13+11*γ)+3)+1
  have h := Nat.mul_le_mul_left β step
  rw [Nat.mul_left_comm β 2] at h
  omega

theorem norm_of_bound (p A B : PTm n) (e : Fin n → ℕ)
    (hB : 0 < termValue B e) (h : naturalTerms.Holds (bounded p A B) e) :
    ‖readGaussian p e‖ ≤ (termValue A e : ℝ)/(termValue B e : ℝ) := by
  change naturalTerms.Holds (RationalArgmin.rationalLE
    (QuadraticRightBoxGrid.normSquare p) (squaredTolerance A B)) e at h
  have hb2 : 0 < termValue (B*B) e := by rw [eval_mul]; exact Nat.mul_pos hB hB
  rw [read_rationalLE_iff,read_normSquare,squaredTolerance,read_normalize _ _ _ hb2,readInteger_nat,
    eval_mul,eval_mul] at h
  push_cast at h
  have hx : (0 : ℝ) ≤ (termValue A e : ℝ)/(termValue B e : ℝ) := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) hx).1
  rw [div_pow]
  simpa only [pow_two] using h

private theorem holds_equal_one (p : PTm n) (e : Fin n → ℕ) :
    naturalTerms.Holds (p ≐ one) e ↔ termValue p e = 1 := Iff.rfl

private theorem read_reference (q J t c r : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (ht : 2 ≤ termValue t e) :
    readGaussian (evaluate (reference q J t c) r) e =
      (reportPolynomial q J t e).eval (readGaussian (chartPoint c r) e+(anchor (termValue J e) : ℂ)) := by
  have hs := (holds_equal_one (status q J t) e).2 (read_returned_status q J t e hq ht)
  have he := StandardArithmetic.eval_eq_single e hs (reference_value q J t c r Prf.hyp0)
  rw [read_eq_of_value_eq e he,read_evaluate,reportPolynomial_eval q J t e _ hq ht,add_sub_cancel_right]
  try rfl

/-- The analytic margin exceeds the stronger error of the actual
returned polynomial at its original stage on each nearby query. -/
theorem report_polynomial_nonzero (q J L : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hL : 0 < termValue L e) {z₀ z : ℂ}
    (hz₀ : InBox (termValue L e) (termValue J e+8) z₀)
    (hnear : ‖z-z₀‖ ≤ 15/(512*(termValue L e : ℝ)))
    (hdisk : ‖z-(anchor (termValue J e) : ℂ)‖ ≤ nearbyRadius (termValue J e))
    (hnz : letI : NeZero (termValue q e) := ⟨hq.ne'⟩
      ∀ w, InWiderBox (termValue L e) (termValue J e+8) w → LFunctionTrivChar₁ (termValue q e) w ≠ 0) :
    (reportPolynomial q J (reportSplitStage q J L) e).eval z ≠ 0 := by
  letI : NeZero (termValue q e) := ⟨hq.ne'⟩
  have ht : 2 ≤ termValue (reportSplitStage q J L) e := by rw [read_split_stage]; omega
  have hm := principal_margin (termValue q e) (termValue L e) (termValue J e+8) hL hnz hz₀ hnear
  have he := report_error q J (reportSplitStage q J L) e hq ht hdisk
  have hprec := stronger_than_nearby_exponent q J L e hL
  have less : (1/2 : ℝ)^(2*termValue (reportSplitStage q J L) e+1) <
      ((2 : ℝ)^nearbyExponent (termValue q e) (termValue L e) (termValue J e+8))⁻¹ := by
    let E := nearbyExponent (termValue q e) (termValue L e) (termValue J e+8)
    let K := 2*termValue (reportSplitStage q J L) e+1
    have hp : (2 : ℝ)^E < (2 : ℝ)^K := pow_lt_pow_right₀ (by norm_num) hprec
    have hi := (inv_lt_inv₀ (show 0 < (2 : ℝ)^K by positivity) (show 0 < (2 : ℝ)^E by positivity)).2 hp
    simpa only [one_div, inv_pow] using hi
  intro hz
  rw [hz,zero_sub,norm_neg] at he
  exact (not_lt_of_ge (hm.trans he)) less

/-- Transfer the same wider-box hypothesis to a local nonzero value
of the literal reference at any rational point in the root test. -/
theorem original_reference_nonzero (q J L i j r : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hL : 0 < termValue L e)
    (hnz : letI : NeZero (termValue q e) := ⟨hq.ne'⟩
      ∀ w, InWiderBox (termValue L e) (termValue J e+8) w → LFunctionTrivChar₁ (termValue q e) w ≠ 0) :
    let H := J+num 8
    let D := resolutionT q L H
    let S := denominatorT q L H D
    let c := vertexCenter J S H j
    (termValue (firstT q L H D) e ≤ termValue i e) →
    (termValue i e ≤ 2*termValue S e) →
    (termValue j e ≤ 2*(termValue H e*termValue S e)) →
    naturalTerms.Holds (distanceBounded (vertexQuery S i) r one (unit (separationPrecision L))) e →
    readGaussian (evaluate (reference q J (reportSplitStage q J L) c) r) e ≠ 0 := by
  intro H D S c hfirst hi hj hnear
  let A := anchor (termValue J e)
  let y := chartPoint c r
  let z := readGaussian y e+(A : ℂ)
  let z₀ := vertex (termValue S e) (termValue H e) (termValue i e) (termValue j e)
  let T := reportSplitStage q J L
  have Hd : termValue H e = termValue J e+8 := by dsimp only [H]; rw [eval_add,eval_numeral]
  have Dd := read_resolutionT q L H e
  have Sd := read_denominatorT q L H D e
  have hD : 0 < termValue D e := by rw [Dd]; exact resolution_pos _ _ _
  have hS : 0 < termValue S e := by
    rw [Sd]
    unfold denominator meshBase PrincipalApproximantBounds.derivativeCap
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hD)
      (Nat.mul_pos (Nat.mul_pos (by decide) hq) (Nat.pow_pos (by omega)))) (Nat.mul_pos (by decide) hL)
  have hfirst' : PrincipalRightBoxGrid.first (termValue q e) (termValue L e) (termValue H e) (termValue D e)
      ≤ termValue i e := by rw [← read_firstT]; exact hfirst
  let Q := termValue q e
  let L' := termValue L e
  let H' := termValue H e
  let D' := termValue D e
  let S' := termValue S e
  let I := termValue i e
  let j' := termValue j e
  have hi4 : I ≤ 4*S' := hi.trans (Nat.mul_le_mul_right S' (by decide))
  have hJ : j' ≤ 2*H'*S' := by simpa only [Nat.mul_assoc] using hj
  have hf : InBox L' H' z₀ := by
    have h₁ : I ≤ 4*denominator Q L' H' D' := Sd ▸ hi4
    have h₂ : j' ≤ 2*H'*denominator Q L' H' D' := Sd ▸ hJ
    have out := PrincipalRightGridCompleteness.vertex_in_box Q L' H' D' hq hL hD hfirst' h₁ h₂
    have se : S' = denominator Q L' H' D' := Sd
    change InBox L' H' (vertex S' H' I j')
    rw [se]
    exact out
  have hlo : S' ≤ 2*I := by
    have l := hf.1
    change 1/2+1/(16*(L' : ℝ)) ≤ (I : ℝ)/(S' : ℝ) at l
    have off : (0 : ℝ) ≤ 1/(16*(L' : ℝ)) :=
      div_nonneg zero_le_one (mul_nonneg (by norm_num) (Nat.cast_nonneg L'))
    have hhalf : (1/2 : ℝ) ≤ (I : ℝ)/(S' : ℝ) :=
      (_root_.le_add_of_nonneg_right off).trans l
    have p := (le_div_iff₀ (Nat.cast_pos.2 hS : (0 : ℝ) < S')).1 hhalf
    exact_mod_cast (show (S' : ℝ) ≤ 2*(I : ℝ) by linarith only [p])
  let w := vertexQuery S i
  let B := unit (separationPrecision L)
  let Γ : List (Fm PTm n) := [
    le one L, le one S, le S (two*i), le i (two*S), le j (two*(H*S)), distanceBounded w r one B]
  have sat : ∀ f ∈ Γ, naturalTerms.Holds f e := by
    intro f hf
    simp only [Γ,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (holds_le _ _ e).2 hL
    · exact (holds_le _ _ e).2 hS
    · exact (holds_le _ _ e).2 (by simpa only [eval_mul,eval_numeral,StandardArithmetic.eval_two] using hlo)
    · exact (holds_le _ _ e).2 (by simpa only [eval_mul,eval_numeral,StandardArithmetic.eval_two] using hi)
    · exact (holds_le _ _ e).2 (by simpa only [eval_mul,eval_numeral,StandardArithmetic.eval_two] using hj)
    · exact hnear
  have Lpos : Γ ⊢[PRAAx] le one L := Prf.hyp0
  have Spos : Γ ⊢[PRAAx] le one S := Prf.hyp0.wk
  have il : Γ ⊢[PRAAx] le S (two*i) := Prf.hyp0.wk.wk
  have ir : Γ ⊢[PRAAx] le i (two*S) := Prf.hyp0.wk.wk.wk
  have jb : Γ ⊢[PRAAx] le j (two*(H*S)) := Prf.hyp0.wk.wk.wk.wk
  have ne : Γ ⊢[PRAAx] distanceBounded w r one B := Prf.hyp0.wk.wk.wk.wk.wk
  have disk := (report_nearby_query (Γ := Γ) J S H i j L r Lpos Spos il ir ne).andE₁
  have chart := chart_query_radius (Γ := Γ) J S H j r Spos (le_refl _) jb disk
  have nx := norm_of_bound y (monus (num 16*QuarticTaylorCoefficientProgram.anchor J) one) (num 16) e
    (by rw [eval_numeral]; decide) (naturalTerms_sound chart e sat)
  have hRadius : ‖z-(A : ℂ)‖ ≤ nearbyRadius (termValue J e) := by
    change ‖readGaussian y e+(A : ℂ)-(A : ℂ)‖ ≤ _
    rw [add_sub_cancel_right]
    refine nx.trans_eq ?_
    have one_read : termValue (one : PTm n) e = 1 := rfl
    rw [eval_monus,eval_mul,eval_numeral,eval_anchor,one_read,Nat.cast_sub]
    · unfold nearbyRadius
      push_cast
      ring
    · have hA := anchor_ge (termValue J e)
      exact_mod_cast (show (1 : ℝ) ≤ (16 : ℝ)*(A : ℝ) by dsimp [A]; linarith)
  have distance := nearby_in_report_coordinates_sharp (Γ := Γ) L c w r Lpos ne
  have nv := (CountedDiskPrincipalTaylorChart.vertex_query_readback (Γ := Γ) J S H i j Spos)
  have vu : readGaussian (chartPoint c w) e = z₀-(A : ℂ) :=
    (read_eq_of_value_eq e (naturalTerms_sound nv e sat)).trans (read_centeredVertex J S H i j e hS)
  have close := norm_of_bound _ (num 15) (num 512*L) e
    (by rw [eval_mul,eval_numeral]; exact Nat.mul_pos (by decide) hL) (naturalTerms_sound distance e sat)
  rw [read_qsub,vu] at close
  simp only [eval_mul,eval_numeral,Nat.cast_mul,Nat.cast_ofNat] at close
  have hdist : ‖z-z₀‖ ≤ 15/(512*(termValue L e : ℝ)) := by
    rw [norm_sub_rev]
    have eq : z₀-z = z₀-(A : ℂ)-readGaussian y e := by dsimp [z]; ring
    rw [eq]
    exact close
  have rhs : 2 ≤ termValue T e := by dsimp only [T]; rw [read_split_stage]; omega
  rw [read_reference q J T c r e hq rhs]
  have hbox : InBox (termValue L e) (termValue J e+8) z₀ := by
    have eqH : H' = termValue J e+8 := Hd
    rw [← eqH]
    exact hf
  exact report_polynomial_nonzero q J L e hq hL hbox hdist hRadius hnz

private theorem holds_not_eq_of_read (p q : PTm n) (e : Fin n → ℕ) (h : readGaussian p e ≠ readGaussian q e) :
    naturalTerms.Holds (neg (p ≐ q)) e := by
  have proof : termValue p e ≠ termValue q e := fun eq => h (read_eq_of_value_eq e eq)
  exact proof

theorem holds_inst_numeral (F : Fm PTm (n+1)) (e : Fin n → ℕ) (i : ℕ) :
    naturalTerms.Holds (F.subst (Syn.inst (num i))) e ↔ naturalTerms.Holds F (Fin.cases i e) := by
  rw [TermModel.holds_subst]
  have h : (fun j => naturalTerms.eval (Syn.inst (num i) j) e) = Fin.cases i e := by
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp only [Fin.cases_zero,Syn.inst_zero,naturalTerms,eval_numeral]
    · rfl
  rw [h]

/-- The original wider-box zero exclusion entails the literal
selected-root guard at every original left vertex in the standard model. -/
theorem original_root_guard (q J L i j : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hL : 0 < termValue L e)
    (hnz : letI : NeZero (termValue q e) := ⟨hq.ne'⟩
      ∀ w, InWiderBox (termValue L e) (termValue J e+8) w → LFunctionTrivChar₁ (termValue q e) w ≠ 0) :
    let H := J+num 8
    let D := resolutionT q L H
    let S := denominatorT q L H D
    let c := vertexCenter J S H j
    let t := reportSplitStage q J L
    let R := selectedRoots q J t c
    (termValue (firstT q L H D) e ≤ termValue i e) →
    (termValue i e ≤ 2*termValue S e) →
    (termValue j e ≤ 2*(termValue H e*termValue S e)) →
    naturalTerms.Holds (rootGuard R (length R) (vertexQuery S i) (unit (separationPrecision L))) e := by
  intro H D S c t R hfirst hi hj
  let z := vertexQuery S i
  let B := unit (separationPrecision L)
  let P := reference q J t c
  have ht : 2 ≤ termValue t e := by dsimp only [t]; rw [read_split_stage]; omega
  have tag := (holds_equal_one (status q J t) e).2 (read_returned_status q J t e hq ht)
  have hn : naturalTerms.Holds (nonvanishingNearby P z B) e := by
    let F := bounded (GaussianRationalMetric.qsub (Syn.shift z) (var 0)) one (Syn.shift B) ⟶
      neg (evaluate (Syn.shift P) (var 0) ≐ qzero)
    change naturalTerms.Holds (.all F) e
    intro u
    apply (holds_inst_numeral F e u).1
    have row : naturalTerms.Holds (distanceBounded z (num u) one B ⟶
        neg (evaluate P (num u) ≐ qzero)) e := by
      intro close
      apply holds_not_eq_of_read (evaluate P (num u)) qzero e
      rw [read_qzero]
      exact original_reference_nonzero q J L i j (num u) e hq hL hnz hfirst hi hj close
    simpa only [F,distanceBounded,Fm.subst_imp,neg,Fm.subst_bot,Fm.subst_eq,subst_bounded,subst_qsub,subst_evaluate,
      subst_qzero,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using row
  let Γ : List (Fm PTm n) := [status q J t ≐ one, nonvanishingNearby P z B]
  have h := selected_guard (Γ := Γ) q J t c z L Prf.hyp0 Prf.hyp0.wk
  exact naturalTerms_sound h e (by
    intro f hf
    simp only [Γ,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    · exact tag
    · exact hn)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalAnalyticClearance
