import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourClearance
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.OneSidedLeftMesh

/-! # The exact height checker reads as the original absolute root separation -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourClearanceReading

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open StandardArithmetic (holds_le holds_lt eval_add eval_mul eval_shift eval_monus eval_succ eval_eq_single eval_zero)
open StandardGaussian (readGaussian readGaussian_represented readInteger readGaussian_subst)
open StandardGaussianFiniteFolds (eval_numeral read_eq_of_value_eq)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open ComplexLogarithmRemainder (im)
open RetainedHorizontalContourClearance (rootGapNumerator rootGapDenominator heightGuard)
open OneSidedLeftMesh (safetyRadius)
open scoped Fm

variable {n : ℕ}

theorem read_ad (x y : PTm n) (e : Fin n → ℕ) :
    (termValue (ad x y) e : ℝ) = |(termValue x e : ℝ)-termValue y e| := by
  rw [ad,eval_add,eval_monus,eval_monus,Nat.cast_add]
  rcases _root_.le_total (termValue x e) (termValue y e) with h | h
  · have h' : (termValue x e : ℝ) ≤ termValue y e := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,_root_.zero_add,Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.2 h')]
    ring
  · have h' : (termValue y e : ℝ) ≤ termValue x e := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,_root_.add_zero,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.2 h')]

/-- The exact computed height gap is the absolute difference from the
imaginary coordinate of the read root. -/
theorem read_root_gap (S tpos tneg r : PTm n) (e : Fin n → ℕ) (hS : 0 < termValue S e) :
    (termValue (rootGapNumerator S tpos tneg r) e : ℝ)/termValue (rootGapDenominator S r) e =
      |((termValue tpos e : ℝ)-termValue tneg e)/termValue S e-(readGaussian r e).im| := by
  let g := im (rawGaussian r)
  have hD : 0 < termValue (rawDen r) e := (holds_le _ _ e).1
    (naturalTerms_sound (raw_den_positive (Γ := []) r) e (by simp))
  have him : (readGaussian r e).im =
      ((termValue g.pos e : ℝ)-termValue g.neg e)/termValue (rawDen r) e := by
    simpa only [g,readInteger] using congrArg Complex.im
      (readGaussian_represented r (rawGaussian r) (rawDen r) e (raw_represents r) hD)
  have hs : (termValue S e : ℝ) ≠ 0 := by positivity
  have hd : (termValue (rawDen r) e : ℝ) ≠ 0 := by positivity
  rw [rootGapNumerator,rootGapDenominator,read_ad,him]
  simp only [eval_add,eval_mul,Nat.cast_add,Nat.cast_mul]
  have dpos : (0 : ℝ) < (termValue S e : ℝ)*termValue (rawDen r) e := by positivity
  conv_lhs => rw [← abs_of_pos dpos,← abs_div]
  congr 1
  field_simp
  ring

theorem read_shift_entry (R : PTm n) (i : ℕ) (e : Fin n → ℕ) :
    readGaussian (entry (Syn.shift R) (var 0)) (Fin.cases i e) = readGaussian (entry R (num i)) e := by
  let v : Fin (n+1) → ℕ := Fin.cases i e
  have hi : naturalTerms.Holds ((var 0 : PTm (n+1)) ≐ num i) v := by
    change i = termValue (num i) v
    rw [eval_numeral]
  have eq := eval_eq_single v hi (entry_congr (.eqRefl (Syn.shift R)) Prf.hyp0)
  rw [read_eq_of_value_eq v eq]
  have shift : entry (Syn.shift R) (num i) = Syn.shift (entry R (num i)) := by
    simp only [Syn.shift,subst_entry,PTm.subst_num]
  rw [shift,Syn.shift,readGaussian_subst]
  rfl

/-- An absolute clearance of the actual root readings is exactly sufficient
for acceptance of the bounded object height guard in the standard model. -/
theorem height_guard_complete (R S tpos tneg A B : PTm n) (e : Fin n → ℕ)
    (hS : 0 < termValue S e) (hB : 0 < termValue B e)
    (hclear : ∀ i < termValue (length R) e,
      (termValue A e : ℝ)/termValue B e ≤
        |((termValue tpos e : ℝ)-termValue tneg e)/termValue S e-(readGaussian (entry R (num i)) e).im|) :
    naturalTerms.Holds (heightGuard R S tpos tneg A B) e := by
  unfold heightGuard
  intro i hi
  let v : Fin (n+1) → ℕ := Fin.cases i e
  let r := entry (Syn.shift R) (var 0)
  have len : termValue (length (Syn.shift R)) v = termValue (length R) e := by
    rw [show length (Syn.shift R) = Syn.shift (length R) from by simp only [Syn.shift,subst_length],eval_shift]
  have i' := (holds_lt _ _ v).1 hi
  change i < termValue (length (Syn.shift R)) v at i'
  rw [len] at i'
  have hs : 0 < termValue (Syn.shift S) v := by rwa [eval_shift]
  have hd : (0 : ℝ) < termValue (rootGapDenominator (Syn.shift S) r) v := by
    have hraw : 0 < termValue (rawDen r) v := (holds_le _ _ v).1
      (naturalTerms_sound (raw_den_positive (Γ := []) r) v (by simp))
    rw [rootGapDenominator,eval_mul]
    positivity
  have hb : (0 : ℝ) < termValue (Syn.shift B) v := by rw [eval_shift]; positivity
  have cmp : (termValue (Syn.shift A) v : ℝ)/termValue (Syn.shift B) v ≤
      (termValue (rootGapNumerator (Syn.shift S) (Syn.shift tpos) (Syn.shift tneg) r) v : ℝ)/
        termValue (rootGapDenominator (Syn.shift S) r) v := by
    rw [read_root_gap _ _ _ _ v hs]
    simpa only [r,v,read_shift_entry,eval_shift] using hclear i i'
  apply (holds_le _ _ v).2
  rw [eval_mul,eval_mul]
  have c := (div_le_div_iff₀ hb hd).1 cmp
  rw [_root_.mul_comm (termValue (rootGapNumerator (Syn.shift S) (Syn.shift tpos) (Syn.shift tneg) r) v : ℝ)] at c
  exact_mod_cast c

/-- Both report height certificates accept the original clearance
`1/(1024*(rootCount+1))` at the two signed heights. -/
theorem report_both_height_guards (R S U : PTm n) (e : Fin n → ℕ)
    (hS : 0 < termValue S e)
    (hclear : ∀ i < termValue (length R) e,
      safetyRadius (termValue (length R) e) ≤
        |(termValue U e : ℝ)/termValue S e-(readGaussian (entry R (num i)) e).im| ∧
      safetyRadius (termValue (length R) e) ≤
        |-(termValue U e : ℝ)/termValue S e-(readGaussian (entry R (num i)) e).im|) :
    let D := num 1024*succ (length R)
    naturalTerms.Holds (heightGuard R S U zero one D) e ∧
      naturalTerms.Holds (heightGuard R S zero U one D) e := by
  let D := num 1024*succ (length R)
  have hD : 0 < termValue D e := by simp only [D,eval_mul,eval_numeral,eval_succ]; positivity
  have radius : (termValue (one : PTm n) e : ℝ)/termValue D e =
      safetyRadius (termValue (length R) e) := by
    simp only [D,safetyRadius,eval_mul,eval_numeral,eval_succ,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,
      Nat.cast_one,show termValue (one : PTm n) e = 1 from rfl,one_div]
  constructor
  · refine height_guard_complete R S U zero one D e hS hD fun i hi => ?_
    simpa only [radius,eval_zero,Nat.cast_zero,_root_.sub_zero] using (hclear i hi).1
  · refine height_guard_complete R S zero U one D e hS hD fun i hi => ?_
    simpa only [radius,eval_zero,Nat.cast_zero,_root_.zero_sub] using (hclear i hi).2


open GeneratedExponentTables (block)
open NonprincipalExponentTaylorSplit (roots status)
open RetainedHorizontalContourFold (queryRows weightRows)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedHorizontalContourClearance (horizontal_fold_of_clearance)
open RetainedRightContourRootSum (perRootFold quotientFold)
open RetainedTaylorRightEdgeSplitMargin (buffer)

variable {Γ : List (Fm PTm n)}

private theorem read_context_eq (a b : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e) (h : Γ ⊢[PRAAx] a ≐ b) :
    readGaussian a e = readGaussian b e :=
  read_eq_of_value_eq e (@naturalTerms_sound n Γ (a ≐ b) h e valid)

/-- A true literal height guard is sufficient for standard-model equality
of the actual horizontal quotient and root folds. -/
theorem read_horizontal_fold_of_true_guard (p y h q ordinal J k S L tpos tneg A B : PTm n)
    (e : Fin n → ℕ) (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A) (hB : Γ ⊢[PRAAx] le one B)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hg : let T := entry (block q) ordinal
      naturalTerms.Holds (heightGuard (roots (sndT T) q (fstT T) J k) S tpos tneg A B) e) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let V := queryRows J S L tpos tneg
    let W := weightRows p y h S L tpos tneg
    readGaussian (quotientFold (buffer q ordinal J k) V W (rowCount S L)) e =
      readGaussian (perRootFold R V W (rowCount S L)) e := by
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let V := queryRows J S L tpos tneg
  let W := weightRows p y h S L tpos tneg
  let a := quotientFold (buffer q ordinal J k) V W (rowCount S L)
  let b := perRootFold R V W (rowCount S L)
  let G := heightGuard R S tpos tneg A B
  have val : ∀ φ ∈ G :: Γ, naturalTerms.Holds φ e := by
    intro φ hφ
    rcases List.mem_cons.1 hφ with rfl | hm
    · exact hg
    · exact valid _ hm
  exact read_context_eq a b e val
    (horizontal_fold_of_clearance p y h q ordinal J k S L tpos tneg A B hS.wk hA.wk hB.wk hs.wk Prf.hyp0)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalContourClearanceReading
