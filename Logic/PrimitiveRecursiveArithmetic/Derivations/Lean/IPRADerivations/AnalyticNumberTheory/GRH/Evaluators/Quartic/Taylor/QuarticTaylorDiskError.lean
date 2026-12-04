import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorReturnedFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.Taylor.QuarticTaylorSplitError

/-!
# Disk value error of the actual scheduled rational split

The original-scale coefficient error is read in the ordinary complex
model, and combined with the computed Taylor value bound. The precision
is the literal disk-stage term and the polynomial uses the actual
translated roots.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorDiskError

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open StandardArithmetic (eval_mul eval_add eval_pw eval_succ eval_two holds_lt holds_le eval_eq_single)
open StandardGaussian (readGaussian readRational readGaussian_congr)
open StandardGaussianFiniteFolds (bufferPolynomial read_evaluate read_eq_of_value_eq
  eval_numeral read_qzero naturalPoint read_naturalPoint)
open StandardGaussianCoefficientError (read_rationalLE read_multiply read_qL1 read_eta norm_eval_sub_le)
open GaussianRationalHorner (evaluate)
open GaussianCoefficientL1 (coefficientNorm subCoefficients)
open QuarticTaylorDiskProgram (diskCost splitStage leading reportRoots)
open QuarticTaylorReturnedFactors (reportPolynomial reportPolynomial_eval buffer_eq_of_horner polynomial_eq_of_nat_evaluation)
open QuarticTaylorSplitProgram (source horizon trim lead degree status returnedPolynomial)
open QuarticTaylorApproximation (anchor terms magnitude innerRadius outerRadius)
open QuarticTaylorComputedApproximation (computedApproximant computedApproximant_error)
open QuarticCharacterReading (character)
open Metric OneSidedSplitPolynomial OneSidedLeftMesh OneSidedLocalMajorant
open scoped Fm Interval BigOperators

variable {n : ℕ}

private theorem holds_eq (s t : PTm n) (e : Fin n → ℕ) :
    naturalTerms.Holds (s ≐ t) e ↔ termValue s e = termValue t e := Iff.rfl

private theorem holds_two (A B : Fm PTm n) (e : Fin n → ℕ)
    (hA : naturalTerms.Holds A e) (hB : naturalTerms.Holds B e) :
    ∀ φ ∈ [A,B], naturalTerms.Holds φ e := by
  intro φ hφ
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hφ
  rcases hφ with rfl | rfl
  · exact hA
  · exact hB

private theorem read_magnitude (m J : PTm n) (e : Fin n → ℕ) :
    termValue (QuarticTaylorDiskProgram.magnitude m J) e =
      magnitude (4*termValue m e+1) (termValue J e) := by
  rw [QuarticTaylorDiskProgram.magnitude,eval_mul,eval_mul,eval_pw,eval_two,eval_numeral,
    eval_succ,QuarticCharacterReading.eval_qchP,eval_pw,eval_succ,eval_two,
    QuarticTaylorCoefficientReading.eval_anchor,magnitude]
  norm_num

private theorem read_diskCost (m J k : PTm n) (e : Fin n → ℕ) :
    termValue (diskCost m J k) e =
      2*(magnitude (4*termValue m e+1) (termValue J e)+1)*
        (anchor (termValue J e)+1)^(terms (4*termValue m e+1) (termValue J e) (termValue k e+1)) := by
  rw [diskCost,eval_mul,eval_mul,eval_two,eval_succ,read_magnitude,eval_pw,eval_succ,
    QuarticTaylorCoefficientReading.eval_anchor,QuarticTaylorBudgets.read_termCount,eval_succ]

private theorem trim_buffer_eq (m J k : PTm n) (e : Fin n → ℕ) :
    bufferPolynomial (trim m J k) e = bufferPolynomial (source m J k) e := by
  apply buffer_eq_of_horner e
  intro u
  exact readGaussian_congr e (GaussianRationalPolynomialDegree.trimmed_evaluation _ _ u
    (QuarticTaylorSplitProgram.source_length m J k))

private theorem source_eval (m J k : PTm n) (e : Fin n → ℕ) (x : ℂ) :
    (bufferPolynomial (source m J k) e).eval x =
      (computedApproximant (termValue m e) (termValue J e) (termValue k e)).eval
        (x+(anchor (termValue J e) : ℂ)) := by
  let P := computedApproximant (termValue m e) (termValue J e) (termValue k e)
  let a : ℂ := anchor (termValue J e)
  have he : bufferPolynomial (source m J k) e = P.comp (Polynomial.X+Polynomial.C a) := by
    apply polynomial_eq_of_nat_evaluation
    intro j
    rw [Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
    have h := QuarticTaylorScheduledTable.read_scheduled m J k (naturalPoint (num j)) e
    rw [read_evaluate,read_naturalPoint,eval_numeral] at h
    exact h
  rw [he,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]

private theorem leading_l1_bound (m J k : PTm n) (e : Fin n → ℕ)
    (hm : Nat.Prime (4*termValue m e+1))
    (h : naturalTerms.Holds (status m J (succ k) ≐ one) e) :
    readRational (GaussianRationalL1.qL1 (lead m J (succ k))) e ≤
      2*((magnitude (4*termValue m e+1) (termValue J e) : ℝ)+1) := by
  let K := succ k
  let C := source m J K
  let N := QuarticTaylorBudgets.termCount m J K
  let s := QuarticTaylorBudgets.coefficientPrecision m J K
  let i := GaussianRationalPolynomialDegree.first C (horizon m J K)
  let j := termValue N e-(termValue i e+1)
  let M : ℝ := magnitude (4*termValue m e+1) (termValue J e)
  have hlen : termValue N e = termValue (succ (horizon m J K)) e := by
    have h₁ := StandardArithmetic.eval_eq e (QuarticTaylorScheduledTable.scheduled_length m J K)
    have h₂ := StandardArithmetic.eval_eq e (QuarticTaylorSplitProgram.source_length m J K)
    exact h₁.symm.trans h₂
  have hin := naturalTerms_sound (GaussianRationalPolynomialDegree.found_of_flag_one C
    (horizon m J K) (Γ := [status m J K ≐ one]) Prf.hyp0) e (by simpa using h)
  have hi : termValue i e < termValue N e := by
    rw [hlen]
    exact (holds_lt _ _ e).1 hin
  have hentry : readGaussian (entry C i) e =
      QuarticTaylorCoefficientError.computedCoefficient (termValue m e) (termValue J e) (termValue s e) j := by
    have he : ([] : List (Fm PTm n)) ⊢[PRAAx] entry C i ≐
        entry (QuarticTaylorCoefficientTable.table N m J s) i :=
      entry_congr (QuarticTaylorCoefficientTable.table_at N m J s) (.eqRefl _)
    rw [readGaussian_congr e he]
    exact QuarticTaylorTableReading.read_entry N m J s i e hi
  have hre := eval_eq_single e h (GaussianRationalPolynomialDegree.trimmed_head C (horizon m J K)
    (Γ := [status m J K ≐ one]) Prf.hyp0)
  have hlead : readGaussian (lead m J K) e =
      QuarticTaylorCoefficientError.computedCoefficient (termValue m e) (termValue J e) (termValue s e) j := by
    change termValue (lead m J K) e =
      termValue (GaussianTranslatedNonconstant.recode (entry C i)) e at hre
    rw [read_eq_of_value_eq e hre,GaussianTranslatedNonconstant.recode,ComplexPhaseReading.read_qadd,
      read_qzero,_root_.zero_add,hentry]
  have htrue := QuarticTaylorApproximation.cauchy_coefficient_norm_le (termValue m e) (termValue J e) hm j
  have hcoeff := QuarticTaylorCoefficientError.computedCoefficient_error
    (termValue m e) (termValue J e) (termValue s e) j hm
  have herr := hcoeff.trans ((div_le_one (by positivity)).2
    (one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num)))
  rw [← hlead] at herr
  have hn := (norm_le_norm_sub_add _ _).trans (_root_.add_le_add herr htrue)
  have he : ‖readGaussian (lead m J K) e‖ ≤ M+1 := hn.trans_eq (_root_.add_comm _ _)
  change readRational (GaussianRationalL1.qL1 (lead m J K)) e ≤ 2*(M+1)
  rw [read_qL1]
  exact (_root_.add_le_add ((Complex.abs_re_le_norm _).trans he)
    ((Complex.abs_im_le_norm _).trans he)).trans_eq (by ring)

private theorem disk_payment (m J k : PTm n) (e : Fin n → ℕ)
    (hm : Nat.Prime (4*termValue m e+1))
    (h : naturalTerms.Holds (status m J (succ k) ≐ one) e) :
    readRational (GaussianRationalL1.qL1 (lead m J (succ k))) e/
      (2 : ℝ)^(termValue (splitStage m J k) e)*
        ((anchor (termValue J e) : ℝ)+1)^(termValue (succ (degree m J (succ k))) e) ≤
      (1/2 : ℝ)^(termValue k e+1) := by
  let q := 4*termValue m e+1
  let hgt := termValue J e
  let N := terms q hgt (termValue k e+1)
  let r : ℝ := (anchor hgt : ℝ)+1
  let M : ℝ := magnitude q hgt
  let l := termValue (QuarticTaylorBudgets.strictBinaryLength (diskCost m J k)) e
  have hl := (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (termValue (diskCost m J k) e)).le
  rw [← QuarticTaylorBudgets.read_strictBinaryLength _ e,read_diskCost] at hl
  have hc : 2*(M+1)*r^N ≤ (2 : ℝ)^l := by
    have ht := Nat.cast_le (α := ℝ).2 hl
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,M,r,N,q,hgt,l] using ht
  have hstage : termValue (splitStage m J k) e = termValue k e+1+l := by
    rw [splitStage,eval_add,eval_succ]
  have hdeg : termValue (succ (degree m J (succ k))) e ≤ N := by
    let K := succ k
    have hd := (holds_le _ _ e).1 (naturalTerms_sound
      (GaussianRationalPolynomialDegree.degree_le (Γ := []) (source m J K) (horizon m J K)) e (by simp))
    have hlen := StandardArithmetic.eval_eq e (QuarticTaylorSplitProgram.source_length m J K)
    have hlen' := StandardArithmetic.eval_eq e (QuarticTaylorScheduledTable.scheduled_length m J K)
    have hterms := QuarticTaylorBudgets.read_termCount m J K e
    rw [eval_succ] at hlen
    rw [source,hlen',hterms,eval_succ] at hlen
    rw [eval_succ]
    change termValue (degree m J K) e+1 ≤ N
    change N = termValue (horizon m J K) e+1 at hlen
    exact (Nat.succ_le_succ hd).trans_eq hlen.symm
  have hr : 1 ≤ r := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hℓ := leading_l1_bound m J k e hm h
  have hproduct : readRational (GaussianRationalL1.qL1 (lead m J (succ k))) e*
      r^(termValue (succ (degree m J (succ k))) e) ≤ 2^l :=
    (mul_le_mul hℓ (pow_le_pow_right₀ hr hdeg) (pow_nonneg (zero_le_one.trans hr) _)
      (mul_nonneg zero_le_two (add_nonneg (Nat.cast_nonneg _) zero_le_one))).trans hc
  change _ / (2 : ℝ)^termValue (splitStage m J k) e *
    r^(termValue (succ (degree m J (succ k))) e) ≤ _
  rw [div_mul_eq_mul_div,hstage,pow_add]
  have he : (1/2 : ℝ)^(termValue k e+1) = 1/(2 : ℝ)^(termValue k e+1) := by
    simp only [_root_.one_div,inv_pow]
  rw [he]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [_root_.one_mul]
  exact (mul_le_mul_of_nonneg_right hproduct (by positivity)).trans_eq (_root_.mul_comm _ _)

private theorem split_buffer_error (m J k : PTm n) (e : Fin n → ℕ)
    (hm : Nat.Prime (4*termValue m e+1))
    (h : naturalTerms.Holds (status m J (succ k) ≐ one) e)
    {x : ℂ} (hx : ‖x‖ ≤ innerRadius (termValue J e)) :
    ‖(bufferPolynomial (returnedPolynomial m J (succ k) (splitStage m J k)) e).eval x-
      (bufferPolynomial (source m J (succ k)) e).eval x‖ ≤ (1/2 : ℝ)^(termValue k e+1) := by
  let K := succ k
  let T := splitStage m J k
  let d := degree m J K
  let C := trim m J K
  let D := returnedPolynomial m J K T
  have hK : naturalTerms.Holds (status m J K ≐ one) e := h
  rcases Nat.eq_zero_or_pos (termValue d e) with hd | hd
  · have hd' : naturalTerms.Holds (d ≐ zero) e := (holds_eq _ _ e).2
      (hd.trans (StandardArithmetic.eval_zero e).symm)
    have he : bufferPolynomial D e = bufferPolynomial (source m J K) e := by
      apply buffer_eq_of_horner e
      intro z
      have heq : [d ≐ zero, status m J K ≐ one] ⊢[PRAAx]
          evaluate D z ≐ evaluate (source m J K) z :=
        QuarticTaylorSplitProgram.constant_evaluation m J K T z Prf.hyp0.wk Prf.hyp0
      have hv := naturalTerms_sound heq e (holds_two _ _ e hd' hK)
      exact read_eq_of_value_eq e ((holds_eq _ _ e).1 hv)
    change ‖(bufferPolynomial D e).eval x-(bufferPolynomial (source m J K) e).eval x‖ ≤ _
    rw [he,sub_self,norm_zero]
    positivity
  · have hg : naturalTerms.Holds (le one d) e := (holds_le _ _ e).2 (by change 1 ≤ termValue d e; omega)
    have hp : [le one d,status m J K ≐ one] ⊢[PRAAx]
        RationalArgmin.rationalLE
          (coefficientNorm (subCoefficients C D (succ d)))
          (RationalArithmetic.multiply (GaussianRationalL1.qL1 (lead m J K))
            (GaussianFactorBudget.eta one (pw two T))) :=
      QuarticTaylorSplitError.returned_coefficient_error m J K T Prf.hyp0.wk Prf.hyp0
    have hnorm := read_rationalLE _ _ e (naturalTerms_sound hp e (holds_two _ _ e hg hK))
    have hden := GaussianFactorBudget.power_positive (Γ := ([] : List (Fm PTm n)))
      two T (le_succ_self one)
    rw [read_multiply,read_eta _ _ e hden,eval_pw,eval_two] at hnorm
    have h₁ : termValue (one : PTm n) e = 1 := rfl
    rw [h₁,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,← div_eq_mul_one_div] at hnorm
    have hC : termValue (length C) e = termValue (succ d) e :=
      StandardArithmetic.eval_eq e (GaussianRationalPolynomialDegree.trimmed_length _ _)
    have hD' : [status m J K ≐ one] ⊢[PRAAx] length D ≐ succ d :=
      (GaussianRationalCoefficientScaling.scaled_length _ _).eqTrans
        (QuarticTaylorSplitProgram.returned_monic_length m J K T Prf.hyp0)
    have hD := eval_eq_single e h hD'
    let r : ℝ := (anchor (termValue J e) : ℝ)+1
    have hr : 1 ≤ r := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hx' : ‖x‖ ≤ r := hx.trans (by unfold innerRadius r; linarith only)
    have hb := norm_eval_sub_le C D (succ d) e hC hD hr hx'
    rw [trim_buffer_eq, norm_sub_rev] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_right hnorm (pow_nonneg (zero_le_one.trans hr) _)).trans
      (disk_payment m J k e hm h))

/-- At any requested precision k≥2, the actual translated split polynomial
approximates the quartic L-function on the original inner disk. -/
theorem reportPolynomial_error (m J k : PTm n) (e : Fin n → ℕ)
    (hm : Nat.Prime (4*termValue m e+1)) (hk : 2 ≤ termValue k e)
    {z : ℂ} (hz : ‖z-(anchor (termValue J e) : ℂ)‖ ≤ innerRadius (termValue J e)) :
    ‖(reportPolynomial m J k e).eval z-(character (termValue m e) hm).LFunction z‖ ≤
      (1/2 : ℝ)^(termValue k e) := by
  have hk' : 3 ≤ termValue (succ k) e := by rw [eval_succ]; omega
  have hs : naturalTerms.Holds (status m J (succ k) ≐ one) e := (holds_eq _ _ e).2
    (QuarticTaylorSplitSuccessReading.read_scheduled_flag m J (succ k) e hm hk')
  have he := split_buffer_error m J k e hm hs hz
  rw [source_eval,sub_add_cancel] at he
  have hc := computedApproximant_error (termValue m e) (termValue J e) (termValue k e+1) hm hz
  rw [reportPolynomial_eval m J k e z hs]
  rw [eval_succ] at he
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((_root_.add_le_add he hc).trans_eq (by rw [pow_succ]; ring))

/-- The original left disk magnitude and center guards hold for this
particular computed split whenever the requested precision is at most an eighth. -/
theorem report_disk_inputs (m J k : PTm n) (e : Fin n → ℕ)
    (hm : Nat.Prime (4*termValue m e+1)) (hk : 3 ≤ termValue k e) (j : ℕ)
    (hj : j ≤ termValue J e) (c : ℂ) (hc : c.re = 2) (hc' : |c.im| ≤ (j : ℝ)+1/2) :
    (∀ z ∈ sphere c (63/32),
      ‖(reportPolynomial m J k e).eval z‖ ≤ 200*(4*termValue m e+1 : ℕ)*(j+8)^2) ∧
      (1/8 : ℝ) ≤ ‖(reportPolynomial m J k e).eval c‖ := by
  apply QuarticApproximantDiskBounds.approximant_disk_inputs (termValue m e) j hm _ c hc hc'
  intro z hz
  have hJ : (j : ℝ) ≤ termValue J e := by exact_mod_cast hj
  have hheight : |c.im| ≤ (termValue J e : ℝ)+1/2 := hc'.trans (_root_.add_le_add hJ le_rfl)
  have hmem := QuarticTaylorApproximation.left_disk_mem_inner_disk (termValue J e) hc hheight hz
  have hb := reportPolynomial_error m J k e hm (by omega) hmem
  exact hb.trans ((pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num) hk).trans_eq (by norm_num))

/-- The checked weighted left-line receiver applies to the actual
translated root list produced from the scheduled table. -/
theorem report_weighted_left_line {β : Type*} (m J k : PTm n) (e : Fin n → ℕ)
    (hm : Nat.Prime (4*termValue m e+1)) (hk : 3 ≤ termValue k e) (Y : ℕ)
    (bins : Finset β) (bottom weight : β → ℝ) (index : β → ℕ) (center : β → ℂ)
    (hw : ∀ b ∈ bins, 0 ≤ weight b)
    (hcre : ∀ b ∈ bins, (center b).re = 2)
    (hcim : ∀ b ∈ bins, (center b).im = bottom b+1/2)
    (hheight : ∀ b ∈ bins, |(center b).im| ≤ (index b : ℝ)+1/2)
    (hindex : ∀ b ∈ bins, index b ≤ termValue J e) :
    let s := Finset.range (termValue (length (reportRoots m J k)) e)
    let α := fun i => readGaussian (entry (reportRoots m J k) (num i)) e
    let leadingValue := readGaussian (leading m J k) e
    let N := meshDivisions s.card (termValue J e) Y
    ∃ i ≤ N, (∀ j ∈ s, safetyRadius s.card < |abscissa N i-(α j).re|) ∧
      (∑ b ∈ bins, weight b*(∫ t in bottom b..(bottom b+1),
        ‖phi s α leadingValue 0 ⟨abscissa N i,t⟩‖)) ≤
        2800*(∑ b ∈ bins, weight b*Real.log (1600*((4*termValue m e+1 : ℕ) : ℝ)*(index b+8)^2)) := by
  let s := Finset.range (termValue (length (reportRoots m J k)) e)
  let α := fun i => readGaussian (entry (reportRoots m J k) (num i)) e
  let leadingValue := readGaussian (leading m J k) e
  have hApprox : ∀ b ∈ bins, ∀ z ∈ closedBall (center b) (63/32),
      ‖(splitPolynomial s α leadingValue).eval z-(character (termValue m e) hm).LFunction z‖ ≤ 1/8 := by
    intro b hb z hz
    have hJ : (index b : ℝ) ≤ termValue J e := by exact_mod_cast hindex b hb
    have hh := (hheight b hb).trans (_root_.add_le_add hJ (show (1/2 : ℝ) ≤ 1/2 from le_rfl))
    have hb' := reportPolynomial_error m J k e hm (by omega)
      (QuarticTaylorApproximation.left_disk_mem_inner_disk (termValue J e) (hcre b hb) hh hz)
    exact hb'.trans ((pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num) hk).trans_eq (by norm_num))
  exact QuarticApproximantDiskBounds.select_weighted_phi_of_quartic_approximation s bins α
    leadingValue (termValue m e) (termValue J e) Y hm bottom weight index center
    hw hcre hcim hheight hApprox

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.QuarticTaylorDiskError
