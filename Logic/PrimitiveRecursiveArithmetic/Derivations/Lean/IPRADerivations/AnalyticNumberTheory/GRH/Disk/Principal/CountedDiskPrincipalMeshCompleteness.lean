import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalMeshBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalAnalyticClearance

/-! The unchanged analytic wider-box hypothesis entails the exact signed
mesh tests for the original scheduled principal polynomial. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 330000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalMeshCompleteness

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open StandardArithmetic (eval_add eval_mul eval_monus eval_succ eval_shift eval_pw eval_two holds_le)
open StandardGaussian (readGaussian readInteger_nat)
open StandardGaussianCoefficientError (read_qsub read_rationalLE_iff)
open StandardGaussianFiniteFolds (eval_numeral read_evaluate)
open CountedDiskPrincipalAnalyticClearance (norm_of_bound holds_inst_numeral)
open CountedDiskPrincipalClearanceGrid (certificate certificateBit certificate_bit mesh reportCertificateBit)
open CountedDiskPrincipalMeshBudget (eligible_query exponent_reserve meshExponent)
open CountedDiskPrincipalNormalizedRoots (subst_chartPoint)
open CountedDiskPrincipalReportMargin (separationPrecision)
open CountedDiskPrincipalSourceClearance (clearanceDenominator)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter vertexQuery)
open CountedDiskRetainedTaylorChart (chartPoint)
open CountedGridResolutionTerm (read_majorantT)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (evaluate subst_evaluate)
open GaussianRationalLowerBounds (lower subst_lower)
open GaussianRationalMetric (bounded distanceBounded squaredTolerance subst_bounded subst_distanceBounded)
open GaussianRationalSquareGrid (grid subst_grid)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open PrincipalRightBoxGrid (vertex)
open PrincipalTaylorNearbyDiskError (computed_error nearbyRadius)
open PrincipalTaylorPrescribedBudget (majorantBits)
open PrincipalTaylorSplit (source)
open QuadraticRightBoxGrid (centeredVertex read_centeredVertex read_normSquare read_normalize)
open QuarticTaylorApproximation (anchor anchor_ge)
open PrincipalTaylorComputedApproximation (computedApproximant)
open QuarticTaylorBudgets (read_binaryLength)
open QuarticTaylorCoefficientReading (eval_anchor)
open WiderBoxMargin (InWiderBox)
open ComplexQuarticBoxCover (InBox)
open DirichletCharacter

variable {n : ℕ}

private theorem read_mesh_exponent (q J L : PTm n) (e : Fin n → ℕ) :
    termValue (meshExponent q J L) e =
      PrincipalNearbyAnalyticMargin.meshExponent (termValue q e) (termValue L e) (termValue J e+8) := by
  simp only [meshExponent,PrincipalNearbyAnalyticMargin.meshExponent,majorantBits,eval_mul,eval_add,
    read_binaryLength,eval_two,eval_numeral,read_majorantT]

private theorem lower_of_norm (p A B : PTm n) (e : Fin n → ℕ)
    (hB : 0 < termValue B e)
    (h : (termValue A e : ℝ)/(termValue B e : ℝ) ≤ ‖readGaussian p e‖) :
    naturalTerms.Holds (lower p A B) e := by
  change naturalTerms.Holds (RationalArgmin.rationalLE
    (squaredTolerance A B) (QuadraticRightBoxGrid.normSquare p)) e
  have hb2 : 0 < termValue (B*B) e := by rw [eval_mul]; exact Nat.mul_pos hB hB
  rw [read_rationalLE_iff,read_normSquare,squaredTolerance,read_normalize _ _ _ hb2,readInteger_nat,
    eval_mul,eval_mul]
  push_cast
  have hx : (0 : ℝ) ≤ (termValue A e : ℝ)/(termValue B e : ℝ) := by positivity
  have hs := (sq_le_sq₀ hx (norm_nonneg _)).2 h
  rw [div_pow] at hs
  simpa only [pow_two] using hs

/-- The unchanged source supplies the mesh test and the stronger
lower norm needed to transfer to the object raw observation. -/
theorem tested_node_margins (q J L S H i j u : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hL : 0 < termValue L e) (hS : 0 < termValue S e)
    (hH : termValue H e = termValue J e+8)
    (hj : termValue j e ≤ 2*(termValue H e*termValue S e))
    (hz₀ : InBox (termValue L e) (termValue J e+8)
      (vertex (termValue S e) (termValue H e) (termValue i e) (termValue j e)))
    (hnz : letI : NeZero (termValue q e) := ⟨hq.ne'⟩
      ∀ w, InWiderBox (termValue L e) (termValue J e+8) w → LFunctionTrivChar₁ (termValue q e) w ≠ 0) :
    let K := succ (reportSplitStage q J L)
    let D := clearanceDenominator q J L
    let M := mesh q J K D
    let B := unit (separationPrecision L)
    let y := chartPoint (vertexCenter J S H j) u
    naturalTerms.Holds (bounded u one one) e →
    naturalTerms.Holds (distanceBounded (vertexQuery S i) u (M+B) (B*M)) e →
    naturalTerms.Holds (lower (evaluate (source q J K) y) (num 3) D) e ∧
      naturalTerms.Holds (lower (evaluate (source q J K) y) (num 3) (unit (meshExponent q J L+two))) e := by
  intro K D M B y hu hn
  let C := QuarticTaylorCoefficientProgram.anchor J
  let A := anchor (termValue J e)
  let z := readGaussian y e+(A : ℂ)
  let z₀ := vertex (termValue S e) (termValue H e) (termValue i e) (termValue j e)
  let Γ : List (Fm PTm n) :=
    [le one q,le one L,le one S,le H (J+num 8),le j (two*(H*S)),bounded u one one,
      distanceBounded (vertexQuery S i) u (M+B) (B*M)]
  have sat : ∀ f ∈ Γ, naturalTerms.Holds f e := by
    intro f hf
    simp only [Γ,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (holds_le _ _ e).2 hq
    · exact (holds_le _ _ e).2 hL
    · exact (holds_le _ _ e).2 hS
    · exact (holds_le _ _ e).2 (by rw [eval_add,eval_numeral,hH])
    · exact (holds_le _ _ e).2 (by simpa only [eval_mul,eval_two] using hj)
    · exact hu
    · exact hn
  have qa : Γ ⊢[PRAAx] le one q := Prf.hyp0
  have La : Γ ⊢[PRAAx] le one L := Prf.hyp0.wk
  have Sa : Γ ⊢[PRAAx] le one S := Prf.hyp0.wk.wk
  have Ha : Γ ⊢[PRAAx] le H (J+num 8) := Prf.hyp0.wk.wk.wk
  have ja : Γ ⊢[PRAAx] le j (two*(H*S)) := Prf.hyp0.wk.wk.wk.wk
  have ua : Γ ⊢[PRAAx] bounded u one one := Prf.hyp0.wk.wk.wk.wk.wk
  have na : Γ ⊢[PRAAx] distanceBounded (vertexQuery S i) u (M+B) (B*M) :=
    Prf.hyp0.wk.wk.wk.wk.wk.wk
  have geo := eligible_query q J L S H i j u qa La Sa Ha ja ua na
  have d := norm_of_bound y (monus (num 16*C) one) (num 16) e
    (by rw [eval_numeral]; decide) (naturalTerms_sound geo.andE₁ e sat)
  have disk : ‖z-(A : ℂ)‖ ≤ nearbyRadius (termValue J e) := by
    dsimp only [z]
    rw [add_sub_cancel_right]
    refine d.trans_eq ?_
    have one_read : termValue (one : PTm n) e = 1 := rfl
    rw [eval_monus,eval_mul,eval_numeral,eval_anchor,one_read,Nat.cast_sub]
    · unfold nearbyRadius
      push_cast
      ring
    · have hA := anchor_ge (termValue J e)
      exact_mod_cast (show (1 : ℝ) ≤ (16 : ℝ)*(A : ℝ) by dsimp [A]; linarith)
  have nearby := norm_of_bound _ (num 31) (num 1024*L) e
    (by rw [eval_mul,eval_numeral]; exact Nat.mul_pos (by decide) hL)
    (naturalTerms_sound geo.andE₂ e sat)
  change ‖readGaussian (GaussianRationalMetric.qsub (centeredVertex J S H i j) y) e‖ ≤ _ at nearby
  rw [read_qsub,read_centeredVertex J S H i j e hS] at nearby
  simp only [eval_mul,eval_numeral,Nat.cast_mul,Nat.cast_ofNat] at nearby
  have close : ‖z-z₀‖ ≤ 31/(1024*(termValue L e : ℝ)) := by
    rw [norm_sub_rev]
    have eq : z₀-z = z₀-(A : ℂ)-readGaussian y e := by dsimp [z]; ring
    rw [eq]
    exact nearby
  letI : NeZero (termValue q e) := ⟨hq.ne'⟩
  let E := PrincipalNearbyAnalyticMargin.meshExponent (termValue q e) (termValue L e) (termValue J e+8)
  have margin := PrincipalNearbyAnalyticMargin.principal_mesh_margin (termValue q e) (termValue L e)
    (termValue J e+8) hL hnz hz₀ close
  have approx := computed_error (termValue q e) (termValue J e) (termValue K e) disk
  have pay := (holds_le _ _ e).1 (naturalTerms_sound (exponent_reserve q J L La) e sat)
  rw [eval_add,eval_mul,eval_numeral,eval_two,read_mesh_exponent] at pay
  change E+8 ≤ 2*termValue K e at pay
  have hpaid : 4*(1/2 : ℝ)^(2*termValue K e) ≤ ((2 : ℝ)^E)⁻¹ := by
    have strong := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
      (show E+2 ≤ 2*termValue K e by omega)
    rw [pow_add] at strong
    simpa only [one_div, ← inv_pow] using
      (show 4*(1/2 : ℝ)^(2*termValue K e) ≤ (1/2 : ℝ)^E by linarith only [strong])
  have hd : termValue D e = 2^(2*termValue K e) := by
    simp only [D,clearanceDenominator,unit,K,eval_mul,eval_pw,eval_two]
  let P := (computedApproximant (termValue q e) (termValue J e) (termValue K e)).eval z
  have tri := norm_sub_norm_le (LFunctionTrivChar₁ (termValue q e) z) P
  rw [norm_sub_rev] at tri
  change ((2 : ℝ)^E)⁻¹ ≤ ‖LFunctionTrivChar₁ (termValue q e) z‖ at margin
  change ‖P-LFunctionTrivChar₁ (termValue q e) z‖ ≤ _ at approx
  have first : 3/(2 : ℝ)^(2*termValue K e) ≤ ‖P‖ := by
    rw [div_eq_mul_inv, ← inv_pow]
    norm_num [one_div] at approx hpaid ⊢
    linarith only [margin,approx,tri,hpaid]
  have second : 3/(2 : ℝ)^(E+2) ≤ ‖P‖ := by
    rw [pow_add]
    norm_num [div_eq_mul_inv, mul_inv_rev, one_div, ← inv_pow] at approx hpaid ⊢
    have half : (1/2 : ℝ)^E ≤ ‖LFunctionTrivChar₁ (termValue q e) z‖ := by
      simpa only [one_div, ← inv_pow] using margin
    linarith only [half,approx,tri,hpaid]
  have den₂ : termValue (unit (meshExponent q J L+two)) e = 2^(E+2) := by
    simp only [unit,eval_pw,eval_two,eval_add,read_mesh_exponent,E]
  constructor
  · apply lower_of_norm _ _ _ e (by rw [hd]; positivity)
    rw [read_evaluate,PrincipalTaylorDiskError.source_eval,eval_numeral,hd,Nat.cast_pow]
    exact first
  · apply lower_of_norm _ _ _ e (by rw [den₂]; positivity)
    rw [read_evaluate,PrincipalTaylorDiskError.source_eval,eval_numeral,den₂,Nat.cast_pow]
    exact second

/-- Every tested node pays the precise original source threshold. -/
theorem tested_node_lower (q J L S H i j u : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hL : 0 < termValue L e) (hS : 0 < termValue S e)
    (hH : termValue H e = termValue J e+8)
    (hj : termValue j e ≤ 2*(termValue H e*termValue S e))
    (hz₀ : InBox (termValue L e) (termValue J e+8)
      (vertex (termValue S e) (termValue H e) (termValue i e) (termValue j e)))
    (hnz : letI : NeZero (termValue q e) := ⟨hq.ne'⟩
      ∀ w, InWiderBox (termValue L e) (termValue J e+8) w → LFunctionTrivChar₁ (termValue q e) w ≠ 0) :
    let K := succ (reportSplitStage q J L)
    let D := clearanceDenominator q J L
    let M := mesh q J K D
    let B := unit (separationPrecision L)
    let y := chartPoint (vertexCenter J S H j) u
    naturalTerms.Holds (bounded u one one) e →
    naturalTerms.Holds (distanceBounded (vertexQuery S i) u (M+B) (B*M)) e →
    naturalTerms.Holds (lower (evaluate (source q J K) y) (num 3) D) e := by
  intro K D M B y hu hn
  exact (tested_node_margins q J L S H i j u e hq hL hS hH hj hz₀ hnz hu hn).1


private theorem bit_of_node_tests (C c z M B D : PTm n) (e : Fin n → ℕ)
    (h : ∀ k : ℕ, let u := entry (grid one M) (num k)
      naturalTerms.Holds (bounded u one one) e →
      naturalTerms.Holds (distanceBounded z u (M+B) (B*M)) e →
      naturalTerms.Holds (lower (evaluate C (chartPoint c u)) (num 3) D) e) :
    termValue (certificateBit C c z M B D) e = 1 := by
  let F : Fm PTm (n+1) :=
    lt (var 0) (length (grid one (Syn.shift M))) ⟶
      bounded (entry (grid one (Syn.shift M)) (var 0)) one one ⟶
      distanceBounded (Syn.shift z) (entry (grid one (Syn.shift M)) (var 0))
        (Syn.shift M+Syn.shift B) (Syn.shift B*Syn.shift M) ⟶
      lower (evaluate (Syn.shift C) (chartPoint (Syn.shift c) (entry (grid one (Syn.shift M)) (var 0))))
        (num 3) (Syn.shift D)
  have cert : naturalTerms.Holds (certificate C c z M B D) e := by
    change naturalTerms.Holds (Fm.all F) e
    intro k
    let u := entry (grid one M) (num k)
    apply (holds_inst_numeral F e k).1
    have row : F.subst (Syn.inst (num k)) =
        (lt (num k) (length (grid one M)) ⟶ bounded u one one ⟶
          distanceBounded z u (M+B) (B*M) ⟶ lower (evaluate C (chartPoint c u)) (num 3) D) := by
      simp only [F,u,Fm.subst_imp,subst_lt,subst_length,subst_grid,subst_entry,subst_bounded,
        subst_distanceBounded,subst_lower,subst_evaluate,subst_chartPoint,PTm.subst_add,PTm.subst_mul,PTm.subst_num,
        one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
    rw [row]
    intro _ hu hn
    exact h k hu hn
  have checked := certificate_bit (Γ := ([] : List (Fm PTm n))) C c z M B D
  exact (naturalTerms_sound checked e (by simp)).2 cert

/-- Original wider-box zero exclusion makes the literal finite signed
certificate bit equal to one at each original active left vertex. -/
theorem original_vertex_bit (q J L S H i j : PTm n) (e : Fin n → ℕ)
    (hq : 0 < termValue q e) (hL : 0 < termValue L e) (hS : 0 < termValue S e)
    (hH : termValue H e = termValue J e+8)
    (hj : termValue j e ≤ 2*(termValue H e*termValue S e))
    (hz₀ : InBox (termValue L e) (termValue J e+8)
      (vertex (termValue S e) (termValue H e) (termValue i e) (termValue j e)))
    (hnz : letI : NeZero (termValue q e) := ⟨hq.ne'⟩
      ∀ w, InWiderBox (termValue L e) (termValue J e+8) w → LFunctionTrivChar₁ (termValue q e) w ≠ 0) :
    termValue (reportCertificateBit q J L S H i j) e = 1 := by
  let K := succ (reportSplitStage q J L)
  let D := clearanceDenominator q J L
  let M := mesh q J K D
  let B := unit (separationPrecision L)
  let C := source q J K
  let c := vertexCenter J S H j
  let z := vertexQuery S i
  change termValue (certificateBit C c z M B D) e = 1
  apply bit_of_node_tests C c z M B D e
  intro k u hu hn
  exact tested_node_lower q J L S H i j u e hq hL hS hH hj hz₀ hnz hu hn

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskPrincipalMeshCompleteness
