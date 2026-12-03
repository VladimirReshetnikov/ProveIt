import IPRADerivations.AnalyticNumberTheory.GRH.RetainedRightContourContinuousMargin

/-! # Standard-model readback of the exact iPRA right-contour folds -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourFoldReading

open_ipra
open Set
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardArithmetic (holds_le holds_lt eval_eq_single eval_add eval_mul eval_monus eval_two)
open StandardGaussian (readGaussian readGaussian_congr)
open StandardGaussianDistance (lower_complete)
open StandardGaussianFiniteFolds (read_sum eval_numeral read_eq_of_value_eq)
open ComplexPhaseReading (read_qmul read_qone)
open StandardGaussianCoefficientError (read_qsub)
open RetainedRightContourRootSum (foldData rootCell cell_at perRootFold quotientFold
  rowCount rowWeight queryRows weightRows query_lookup weight_lookup retained_right_height)
open GaussianRationalFubini (columnFirst column column_entry column_sum_at)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (qsub)
open GaussianRationalReciprocal (reciprocal qone)
open GaussianRationalLowerBounds (lower reciprocal_identity_of_lower)
open GaussianRationalSumSegments (segment segment_lookup)
open RetainedRightContourQuadrature (windowNode sampledWindow)
open RetainedRightContourPoleQuadrature (poleSum)
open RetainedRightContourContinuousMargin (split_root_clearance split_root_quadrature)
open RetainedTaylorRightEdgeSplitMargin (buffer)
open GeneratedExponentTables (block count)
open NonprincipalExponentTaylorSplit (roots status leading)
open QuadraticRightBoxGrid (centeredVertex read_centeredVertex)
open OneSidedPerronInversion (eulerPoint eulerPoint_re eulerPoint_im)
open scoped BigOperators Fm Interval

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem read_object_eq (a b : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e) (h : Γ ⊢[PRAAx] a ≐ b) :
    readGaussian a e = readGaussian b e :=
  read_eq_of_value_eq e (@naturalTerms_sound n Γ (a ≐ b) h e valid)

/-- The coded reciprocal agrees with the ordinary reciprocal once the
standard reading of its input is nonzero. -/
theorem read_reciprocal (q : PTm n) (e : Fin n → ℕ) (hq : readGaussian q e ≠ 0) :
    readGaussian (reciprocal q) e = (readGaussian q e)⁻¹ := by
  have hp : 0 < ‖readGaussian q e‖ := norm_pos_iff.2 hq
  obtain ⟨R, hR⟩ := exists_nat_gt (1/‖readGaussian q e‖)
  have hRp : (0 : ℝ) < R := (by positivity : (0 : ℝ) < 1/‖readGaussian q e‖).trans hR
  have hRnat : 0 < R := by exact_mod_cast hRp
  have bound : 1/(R : ℝ) ≤ ‖readGaussian q e‖ := (div_le_iff₀ hRp).2
    (by rw [_root_.mul_comm]; exact ((div_lt_iff₀ hp).1 hR).le)
  let b : PTm n := num R
  let Δ := [le one b,lower q one b]
  have hbr : 0 < termValue b e := by simpa only [b,eval_numeral] using hRnat
  have val : ∀ φ ∈ Δ, naturalTerms.Holds φ e := by
    intro φ hφ
    simp only [Δ,List.mem_cons,List.not_mem_nil,or_false] at hφ
    rcases hφ with rfl | rfl
    · exact (holds_le _ _ e).2 hbr
    · exact lower_complete q one b e hbr (by
        simpa only [b,eval_numeral,show termValue (one : PTm n) e = 1 from rfl,Nat.cast_one] using bound)
  have inv : Δ ⊢[PRAAx] qmul q (reciprocal q) ≐ qone :=
    reciprocal_identity_of_lower q one b (le_refl _) Prf.hyp0 Prf.hyp0.wk
  have he := read_object_eq (qmul q (reciprocal q)) qone e val inv
  have hs : readGaussian q e*readGaussian (reciprocal q) e = 1 :=
    (read_qmul q (reciprocal q) e).symm.trans (he.trans (read_qone e))
  rw [← one_div]
  exact (eq_div_iff hq).2 ((_root_.mul_comm _ _).trans hs)

/-- The actual finite root-first fold reads as a sum over each root
index and each mesh index, with one reciprocal at every such cell. -/
theorem read_perRootFold (R V W N : PTm n) (e : Fin n → ℕ)
    (hne : ∀ i < termValue (length R) e, ∀ j < termValue N e,
      readGaussian (entry V (num j)) e ≠ readGaussian (entry R (num i)) e) :
    readGaussian (perRootFold R V W N) e =
      ∑ i ∈ Finset.range (termValue (length R) e), ∑ j ∈ Finset.range (termValue N e),
        readGaussian (entry W (num j)) e*
          (readGaussian (entry V (num j)) e-readGaussian (entry R (num i)) e)⁻¹ := by
  rw [perRootFold,columnFirst,read_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [readGaussian_congr e (column_sum_at rootCell (num i) N (foldData R V W)), column,read_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [readGaussian_congr e (column_entry rootCell (num j) (num i) (foldData R V W)),
    readGaussian_congr e (cell_at R V W (num j) (num i)),read_qmul,read_reciprocal,read_qsub]
  rw [read_qsub]
  exact sub_ne_zero.2 (hne i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj))

private theorem read_segment_entry (Q a N : PTm n) (j : ℕ) (e : Fin n → ℕ)
    (hj : j < termValue N e) :
    readGaussian (entry (segment Q a N) (num j)) e = readGaussian (entry Q (a+num j)) e := by
  have hold : naturalTerms.Holds (lt (num j) N) e :=
    (holds_lt _ _ e).2 (by simpa only [eval_numeral] using hj)
  exact read_eq_of_value_eq e (eval_eq_single e hold (segment_lookup Q a N (num j) Prf.hyp0))

private theorem row_cursor (S H U : PTm n) (e : Fin n → ℕ) (j : ℕ) :
    termValue (monus (S*H) U+num j) e = termValue S e*termValue H e-termValue U e+j := by
  rw [eval_add,eval_monus,eval_mul,eval_numeral]

private theorem cursor_lt (S H U : PTm n) (e : Fin n → ℕ) (j : ℕ)
    (hU : termValue U e ≤ termValue S e*termValue H e) (hj : j < 2*termValue U e) :
    naturalTerms.Holds (lt (monus (S*H) U+num j) (rowCount S H)) e := by
  apply (holds_lt _ _ e).2
  rw [row_cursor]
  simp only [rowCount,eval_mul,eval_two]
  omega

private theorem read_centered_right (J S H U : PTm n) (e : Fin n → ℕ) (j : ℕ)
    (hS : 0 < termValue S e) (hU : termValue U e ≤ termValue S e*termValue H e) :
    readGaussian (centeredVertex J S H (two*S) (monus (S*H) U+num j)) e =
      eulerPoint (windowNode (termValue S e) (termValue U e) j) -
        (QuarticTaylorApproximation.anchor (termValue J e) : ℂ) := by
  rw [read_centeredVertex _ _ _ _ _ e hS]
  congr 1
  have hS' : (termValue S e : ℝ) ≠ 0 := by positivity
  apply Complex.ext
  · simp only [PrincipalRightBoxGrid.vertex,eulerPoint_re,eval_mul,eval_two,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_div_cancel_right₀ 2 hS'
  · simp only [PrincipalRightBoxGrid.vertex,eulerPoint_im,row_cursor,windowNode,
      Nat.cast_add,Nat.cast_sub hU,Nat.cast_mul]
    field_simp
    ring

private theorem read_window_query (J S H U : PTm n) (e : Fin n → ℕ) (j : ℕ)
    (hS : 0 < termValue S e) (hU : termValue U e ≤ termValue S e*termValue H e)
    (hj : j < 2*termValue U e) :
    let V := segment (queryRows J S H) (monus (S*H) U) (two*U)
    readGaussian (entry V (num j)) e =
      eulerPoint (windowNode (termValue S e) (termValue U e) j) -
        (QuarticTaylorApproximation.anchor (termValue J e) : ℂ) := by
  dsimp only
  rw [read_segment_entry _ _ _ j e (by simpa only [eval_mul,eval_two] using hj)]
  rw [read_eq_of_value_eq e (eval_eq_single e (cursor_lt S H U e j hU hj)
    (query_lookup J S H (monus (S*H) U+num j) Prf.hyp0))]
  exact read_centered_right J S H U e j hS hU

private theorem read_window_weight (p y h S H U : PTm n) (e : Fin n → ℕ) (j : ℕ)
    (hU : termValue U e ≤ termValue S e*termValue H e) (hj : j < 2*termValue U e) :
    let W := segment (weightRows p y h S H) (monus (S*H) U) (two*U)
    readGaussian (entry W (num j)) e =
      readGaussian (rowWeight p y h S H (num (termValue S e*termValue H e-termValue U e+j))) e := by
  dsimp only
  rw [read_segment_entry _ _ _ j e (by simpa only [eval_mul,eval_two] using hj)]
  rw [read_eq_of_value_eq e (eval_eq_single e (cursor_lt S H U e j hU hj)
    (weight_lookup p y h S H (monus (S*H) U+num j) Prf.hyp0))]
  let a : PTm n := monus (S*H) U+num j
  let b : PTm n := num (termValue S e*termValue H e-termValue U e+j)
  have eq : [a ≐ b] ⊢[PRAAx] rowWeight p y h S H a ≐ rowWeight p y h S H b := by
    ipra_congr (rowWeight (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
      with [.eqRefl p,.eqRefl y,.eqRefl h,.eqRefl S,.eqRefl H,Prf.hyp0]
  have hold : naturalTerms.Holds (a ≐ b) e := by
    change termValue a e = termValue b e
    simpa only [a,b,eval_numeral] using row_cursor S H U e j
  exact read_eq_of_value_eq e (eval_eq_single e hold eq)

private theorem window_node_mem (S H U : PTm n) (e : Fin n → ℕ) (j : ℕ)
    (hS : 0 < termValue S e) (hU : termValue U e ≤ termValue S e*termValue H e)
    (hj : j < 2*termValue U e) :
    windowNode (termValue S e) (termValue U e) j ∈ Icc (-(termValue H e : ℝ)) (termValue H e) := by
  let s := termValue S e
  let u := termValue U e
  have hs : (0 : ℝ) < s := by exact_mod_cast hS
  have hu : (u : ℝ)/s ≤ termValue H e :=
    (div_le_iff₀ hs).2 (by rw [_root_.mul_comm]; exact_mod_cast hU)
  have hj' : (j : ℝ) ≤ 2*(u : ℝ) := by exact_mod_cast hj.le
  have hj'' := div_le_div_of_nonneg_right hj' hs.le
  change -(termValue H e : ℝ) ≤ -(u : ℝ)/s+(j : ℝ)/s ∧ -(u : ℝ)/s+(j : ℝ)/s ≤ termValue H e
  rw [neg_div] at *
  constructor <;> linarith [show (0 : ℝ) ≤ (j : ℝ)/s by positivity, mul_div_assoc 2 (u : ℝ) s ▸ hj'']


/-- The standard pole sum of every physical occurrence in the literal
retained split, using the original shift from the centered root table. -/
noncomputable def retainedPoleSum (q ordinal J k : PTm n) (e : Fin n → ℕ) : ℝ → ℂ :=
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let a := QuarticTaylorApproximation.anchor (termValue J e)
  poleSum (Finset.range (termValue (length R) e)) (fun i => readGaussian (entry R (num i)) e+(a : ℂ))

/-- At the original rational height, the standard reading of the exact
root fold is the sampled sum used in the quadrature theorem. -/
theorem read_retained_perRootFold (p y h q ordinal J k S H U : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (hk : Γ ⊢[PRAAx] le (num 550) k)
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one)
    (hS : 0 < termValue S e) (hU : termValue U e ≤ termValue S e*termValue H e) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let a := monus (S*H) U
    let N := two*U
    let V := segment (queryRows J S H) a N
    let W := segment (weightRows p y h S H) a N
    readGaussian (perRootFold R V W N) e =
      sampledWindow p y h S H U e (retainedPoleSum q ordinal J k e) := by
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let a := monus (S*H) U
  let N := two*U
  let V := segment (queryRows J S H) a N
  let W := segment (weightRows p y h S H) a N
  let ids := Finset.range (termValue (length R) e)
  let anchor := QuarticTaylorApproximation.anchor (termValue J e)
  let α := fun i => readGaussian (entry R (num i)) e+(anchor : ℂ)
  let b := readGaussian (leading (sndT T) q (fstT T) J k) e
  let M : ℝ := 1+‖b‖+(2+termValue H e)+(∑ i ∈ ids, ‖α i‖)
  have hM : 0 < M := by
    have hsum : 0 ≤ ∑ i ∈ ids, ‖α i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    dsimp only [M]
    linarith [norm_nonneg b,Nat.cast_nonneg (α := ℝ) (termValue H e)]
  have hep : 0 < 1/(8*M^(ids.card+1)) := one_div_pos.2 (mul_pos (by norm_num) (pow_pos hM _))
  have rows : termValue N e = 2*termValue U e := by rw [eval_mul,eval_two]
  have diff (j i : ℕ) (hj : j < 2*termValue U e) :
      readGaussian (entry V (num j)) e-readGaussian (entry R (num i)) e =
        eulerPoint (windowNode (termValue S e) (termValue U e) j)-α i := by
    rw [read_window_query J S H U e j hS hU hj]
    dsimp only [α]
    ring
  have hne (i : ℕ) (hi : i < termValue (length R) e) (j : ℕ) (hj : j < termValue N e) :
      readGaussian (entry V (num j)) e ≠ readGaussian (entry R (num i)) e := by
    rw [rows] at hj
    apply sub_ne_zero.1
    rw [diff j i hj]
    have ht := window_node_mem S H U e j hS hU hj
    have clear := split_root_clearance q ordinal J k H e valid hq ho hH hk hs _ ht i (Finset.mem_range.2 hi)
    exact norm_pos_iff.1 (hep.trans_le clear)
  change readGaussian (perRootFold R V W N) e = _
  rw [read_perRootFold R V W N e hne,Finset.sum_comm,rows]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  change (∑ i ∈ ids, readGaussian (entry W (num j)) e*
      (readGaussian (entry V (num j)) e-readGaussian (entry R (num i)) e)⁻¹) =
    readGaussian (rowWeight p y h S H (num (termValue S e*termValue H e-termValue U e+j))) e*
      (∑ i ∈ ids, (eulerPoint (windowNode (termValue S e) (termValue U e) j)-α i)⁻¹)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [diff j i hj']
  exact congrArg (fun w : ℂ => w*(eulerPoint (windowNode (termValue S e) (termValue U e) j)-α i)⁻¹)
    (read_window_weight p y h S H U e j hU hj')

/-- The exact original quotient fold reads as the same sampled integral
after the checked finite iPRA interchange at the selected height. -/
theorem read_retained_quotientFold (p y h q ordinal J k S H U : PTm n) (e : Fin n → ℕ)
    (valid : ∀ φ ∈ Γ, naturalTerms.Holds φ e)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt ordinal (count q))
    (hS : Γ ⊢[PRAAx] le one S) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hk : Γ ⊢[PRAAx] le (num 550) k) (hU : Γ ⊢[PRAAx] le U (S*H))
    (hs : let T := entry (block q) ordinal
      Γ ⊢[PRAAx] status (sndT T) q (fstT T) J k ≐ one) :
    let a := monus (S*H) U
    let N := two*U
    let V := segment (queryRows J S H) a N
    let W := segment (weightRows p y h S H) a N
    readGaussian (quotientFold (buffer q ordinal J k) V W N) e =
      sampledWindow p y h S H U e (retainedPoleSum q ordinal J k e) := by
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let a := monus (S*H) U
  let N := two*U
  let V := segment (queryRows J S H) a N
  let W := segment (weightRows p y h S H) a N
  have eq := retained_right_height p y h q ordinal J k S H U hq ho hS hH hk hU hs
  have hSn : 0 < termValue S e := (holds_le _ _ e).1 (naturalTerms_sound hS e valid)
  have hUn : termValue U e ≤ termValue S e*termValue H e := by
    have hu := (holds_le _ _ e).1 (naturalTerms_sound hU e valid)
    simpa only [eval_mul] using hu
  exact (read_object_eq (quotientFold (buffer q ordinal J k) V W N) (perRootFold R V W N)
    e valid eq).trans (read_retained_perRootFold p y h q ordinal J k S H U e valid hq ho hH hk hs hSn hUn)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourFoldReading
