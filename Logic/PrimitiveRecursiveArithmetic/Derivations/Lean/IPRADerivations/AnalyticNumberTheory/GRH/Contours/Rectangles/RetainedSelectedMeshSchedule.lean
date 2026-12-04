import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedSelectedMeshPayment

/-! # Payment at the original selected contour and its fixed-location refinements -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSelectedMeshSchedule

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms_sound)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open StandardArithmetic (eval_add eval_mul eval_pw eval_succ eval_zero eval_two holds_le)
open StandardGaussianFiniteFolds (eval_numeral)
open GeneratedExponentTables (block)
open NonprincipalExponentTaylorSplit (roots)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator read_selected_mesh
  crossingCount read_selected_crossing_count)
open RetainedRectangleMeshCap (sizeBase)
open RetainedSelectedMeshPayment (horizontalNumerator leftNumeratorBudget rightNumerator meshNumerator mesh_bound)
open RetainedSelectedRectangleVerifier (errorBudgets samplingPrecision sampling_precision_power)

variable {n : ℕ}

/-- The exact denominator of the report's safety radius. -/
def safetyDenominator (R : PTm n) : PTm n := num 1024*succ (length R)

/-- The report's original number of left-selection mesh intervals. -/
def reportLeftDivisions (R J y h : PTm n) : PTm n :=
  pw (safetyDenominator R) (num 2)*(num 10000*(J+num 2)*pw (sizeBase y h) (num 2)*succ (length R))

/-- The report's original number of height-selection mesh intervals. -/
def reportHeightDivisions (R : PTm n) : PTm n := pw (num 1024) (num 2)*pw (succ (length R)) (num 3)

/-- Exact reading of the two selection schedules and their safety radius. -/
theorem read_report_divisions (R J y h : PTm n) (e : Fin n → ℕ) :
    termValue (reportLeftDivisions R J y h) e =
      OneSidedLeftMesh.meshDivisions (termValue (length R) e) (termValue J e) (termValue y e+termValue h e) ∧
    termValue (reportHeightDivisions R) e = OneSidedHorizontalMesh.horizontalDivisions (termValue (length R) e) ∧
    1/(termValue (safetyDenominator R) e : ℝ) = OneSidedLeftMesh.safetyRadius (termValue (length R) e) := by
  simp only [reportLeftDivisions,reportHeightDivisions,safetyDenominator,sizeBase,eval_pw,eval_mul,eval_add,
    eval_succ,eval_numeral,OneSidedLeftMesh.meshDivisions,OneSidedHorizontalMesh.horizontalDivisions,
    OneSidedLeftMesh.safetyRadius,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,one_div,and_self]

private theorem original_mesh_rates (d j Z G M : ℝ) (hd : 0 ≤ d) (hj : 0 ≤ j)
    (hZ : 0 < Z) (hG : 0 < G) (hM : 0 < M) :
    let S := 8*(G^2*(10000*(j+2)*Z^2*(d+1)))*M
    32*Z^2*d*G^2/S ≤ 1/(2500*(j+2)*M) ∧
      288*(j+1)*Z^3*d*G^2/S ≤ 9*Z/(2500*M) := by
  let S := 8*(G^2*(10000*(j+2)*Z^2*(d+1)))*M
  have hd₁ : 0 < d+1 := by linarith
  have hj₂ : 0 < j+2 := by linarith
  have droots : d/(d+1) ≤ 1 := (div_le_one hd₁).2 (by linarith)
  have jratio : (j+1)/(j+2) ≤ 1 := (div_le_one hj₂).2 (by linarith)
  have hrat : (j+1)/(j+2)*(d/(d+1)) ≤ 1 :=
    (mul_le_mul jratio droots (by positivity) (show (0 : ℝ) ≤ 1 from zero_le_one)).trans_eq (by ring)
  constructor
  · change 32*Z^2*d*G^2/S ≤ _
    rw [show 32*Z^2*d*G^2/S = (d/(d+1))*(1/(2500*(j+2)*M)) by
      dsimp only [S]; field_simp; ring]
    exact (mul_le_mul_of_nonneg_right droots (by positivity)).trans_eq (by ring)
  · change 288*(j+1)*Z^3*d*G^2/S ≤ _
    rw [show 288*(j+1)*Z^3*d*G^2/S = ((j+1)/(j+2)*(d/(d+1)))*(9*Z/(2500*M)) by
      dsimp only [S]; field_simp; ring]
    exact (mul_le_mul_of_nonneg_right hrat (by positivity)).trans_eq (by ring)

/-- The original selection schedule already pays explicit horizontal
and left allowances. The remaining right allowance is the actual
integer cap divided by the existing common mesh denominator. -/
theorem original_selected_mesh_bound (y h q ordinal J k H a b : PTm n) (e : Fin n → ℕ)
    (hh : 0 < termValue h e) (hJ : termValue (sizeBase y h) e ≤ termValue J e)
    (hb : let T := entry (block q) ordinal
      let R := roots (sndT T) q (fstT T) J k
      termValue b e ≤ termValue (reportHeightDivisions R) e) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let N := reportLeftDivisions R J y h
    let M := reportHeightDivisions R
    let S := meshDenominator N M
    let L := leftNumerator N M a
    let U := heightNumerator J N M b
    let t := OneSidedHorizontalMesh.height (termValue J e) (termValue M e) (termValue b e)
    let G := safetyDenominator R
    let η := 1/(termValue G e : ℝ)
    (errorBudgets y h q ordinal J k H S L U one G e t η).1 ≤
      1/(2500*((termValue J e : ℝ)+2)*termValue M e)+
      9*(termValue (sizeBase y h) e : ℝ)/(2500*termValue M e)+
      (termValue (rightNumerator y h q ordinal J k H R) e : ℝ)/termValue S e := by
  let T := entry (block q) ordinal
  let R := roots (sndT T) q (fstT T) J k
  let N := reportLeftDivisions R J y h
  let M := reportHeightDivisions R
  let S := meshDenominator N M
  let L := leftNumerator N M a
  let U := heightNumerator J N M b
  let G := safetyDenominator R
  let d := termValue (length R) e
  let j := termValue J e
  let Z := termValue (sizeBase y h) e
  let t := OneSidedHorizontalMesh.height j (termValue M e) (termValue b e)
  have hN : 0 < termValue N e := by
    rw [(read_report_divisions R J y h e).1]
    have positive (n j Y : ℕ) : 0 < OneSidedLeftMesh.meshDivisions n j Y := by
      unfold OneSidedLeftMesh.meshDivisions
      exact Nat.mul_pos (pow_pos (Nat.mul_pos (Nat.succ_pos 1023) (Nat.succ_pos n)) 2)
        (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos 9999) (Nat.succ_pos (j+1)))
          (pow_pos (Nat.succ_pos Y) 2)) (Nat.succ_pos n))
    exact positive _ _ _
  have hM : 0 < termValue M e := by
    rw [(read_report_divisions R J y h e).2.1]
    have positive (n : ℕ) : 0 < OneSidedHorizontalMesh.horizontalDivisions n := by
      unfold OneSidedHorizontalMesh.horizontalDivisions
      exact Nat.mul_pos (pow_pos (Nat.succ_pos 1023) 2) (pow_pos (Nat.succ_pos n) 3)
    exact positive _
  have hG : 0 < termValue G e := by
    simp only [G,safetyDenominator,eval_mul,eval_succ,eval_numeral]
    exact Nat.mul_pos (by decide) (Nat.succ_pos _)
  have hZ : 0 < Z := by
    simp only [Z,sizeBase,eval_succ]
    exact Nat.succ_pos _
  obtain ⟨hS,_,height⟩ := read_selected_mesh J N M a b e hN hM
  have ht := OneSidedHorizontalMesh.height_mem (j : ℝ) hM hb
  have tlo : (Z : ℝ) ≤ t := (show (Z : ℝ) ≤ j from Nat.cast_le.2 hJ).trans ht.1
  have hη : 0 < (1 : ℝ)/termValue G e := one_div_pos.2 (Nat.cast_pos.2 hG)
  have base := mesh_bound y h q ordinal J k H S L U one G G e t _ hh hS (show 0 < 1 from Nat.one_pos) hG hG height.symm
    tlo ht.2 hη (by rw [one_div_div,_root_.div_one])
  refine base.trans ?_
  have eqN : (termValue N e : ℝ) = (termValue G e : ℝ)^2*(10000*((j : ℝ)+2)*(Z : ℝ)^2*((d : ℝ)+1)) := by
    simp only [N,reportLeftDivisions,eval_pw,eval_mul,eval_add,eval_succ,eval_numeral,
      Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,G,j,d,Z]
  have eqS : (termValue S e : ℝ) = 8*(termValue N e : ℝ)*termValue M e := by
    simp only [S,meshDenominator,eval_mul,eval_numeral,Nat.cast_mul,Nat.cast_ofNat]
  have rates := original_mesh_rates (d : ℝ) (j : ℝ) (Z : ℝ) (termValue G e : ℝ) (termValue M e : ℝ)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_pos.2 hZ) (Nat.cast_pos.2 hG) (Nat.cast_pos.2 hM)
  dsimp only at rates
  rw [← eqN,← eqS] at rates
  have hread : (termValue (horizontalNumerator y h R G) e : ℝ) = 32*(Z : ℝ)^2*d*(termValue G e : ℝ)^2 := by
    simp only [horizontalNumerator,eval_mul,eval_pw,eval_two,eval_numeral,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat,Z,d]
  have lread : (termValue (leftNumeratorBudget y h J R G) e : ℝ) =
      288*((j : ℝ)+1)*(Z : ℝ)^3*d*(termValue G e : ℝ)^2 := by
    simp only [leftNumeratorBudget,eval_mul,eval_pw,eval_numeral,eval_succ,eval_zero,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,Nat.zero_add,Z,j,d]
  change (termValue (horizontalNumerator y h R G+leftNumeratorBudget y h J R G+
    rightNumerator y h q ordinal J k H R) e : ℝ)/termValue S e ≤ _
  rw [eval_add,eval_add,Nat.cast_add,Nat.cast_add,add_div,add_div,hread,lread]
  exact add_le_add (add_le_add rates.1 rates.2) le_rfl

/-- A dyadic multiplier large enough for the entire certified mesh numerator. -/
def meshFactor (v C : PTm n) : PTm n := pw two (samplingPrecision v C)

private theorem read_positive_factor (v C : PTm n) (e : Fin n → ℕ) : 0 < termValue (meshFactor v C) e := by
  rw [meshFactor,eval_pw,eval_two]
  positivity

/-- Scale the chosen abscissa index and its resolution together. This
does not move the selected vertical line. -/
theorem refined_abscissa (v C N a : PTm n) (e : Fin n → ℕ) (hN : 0 < termValue N e) :
    OneSidedLeftMesh.abscissa (termValue (meshFactor v C*N) e) (termValue (meshFactor v C*a) e) =
      OneSidedLeftMesh.abscissa (termValue N e) (termValue a e) := by
  have hF : (0 : ℝ) < termValue (meshFactor v C) e := Nat.cast_pos.2 (read_positive_factor v C e)
  have hn : (0 : ℝ) < termValue N e := Nat.cast_pos.2 hN
  simp only [OneSidedLeftMesh.abscissa,eval_mul,Nat.cast_mul]
  field_simp

/-- The refined mesh uses the same crossed occurrences, hence the
integer count agrees before and after changing the common denominator. -/
theorem refined_crossing_count (v C q ordinal J k N M a b : PTm n) (e : Fin n → ℕ)
    (hN : 0 < termValue N e) (hM : 0 < termValue M e) :
    let T := entry (block q) ordinal
    let R := roots (sndT T) q (fstT T) J k
    let F := meshFactor v C
    termValue (crossingCount J (meshDenominator (F*N) M) (leftNumerator (F*N) M (F*a))
      (heightNumerator J (F*N) M b) R) e =
    termValue (crossingCount J (meshDenominator N M) (leftNumerator N M a)
      (heightNumerator J N M b) R) e := by
  have hFN : 0 < termValue (meshFactor v C*N) e := by
    rw [eval_mul]
    exact Nat.mul_pos (read_positive_factor v C e) hN
  dsimp only
  rw [read_selected_crossing_count q ordinal J k (meshFactor v C*N) M (meshFactor v C*a) b e hFN hM,
    read_selected_crossing_count q ordinal J k N M a b e hN hM,refined_abscissa v C N a e hN]

/-- The refined common mesh is adequate for `2^(-v)`. It varies only
in resolution, using the same root data and selected rectangle. -/
theorem refined_selected_mesh_paid (v y h q ordinal J k H N M a b A B D : PTm n) (e : Fin n → ℕ)
    (hh : 0 < termValue h e) (hN : 0 < termValue N e) (hM : 0 < termValue M e)
    (hA : 0 < termValue A e) (hB : 0 < termValue B e) (hD : 0 < termValue D e)
    (hJ : termValue (sizeBase y h) e ≤ termValue J e) (hb : termValue b e ≤ termValue M e)
    (η : ℝ) (hη : 0 < η) (hηD : 1/η ≤ (termValue D e : ℝ)) :
    let C := meshNumerator y h q ordinal J k H B D
    let F := meshFactor v C
    let S := meshDenominator (F*N) M
    let L := leftNumerator (F*N) M (F*a)
    let U := heightNumerator J (F*N) M b
    let t := OneSidedHorizontalMesh.height (termValue J e) (termValue M e) (termValue b e)
    (errorBudgets y h q ordinal J k H S L U A B e t η).1 ≤ 1/(2 : ℝ)^(termValue v e) := by
  let C := meshNumerator y h q ordinal J k H B D
  let F := meshFactor v C
  let S := meshDenominator (F*N) M
  let L := leftNumerator (F*N) M (F*a)
  let U := heightNumerator J (F*N) M b
  let t := OneSidedHorizontalMesh.height (termValue J e) (termValue M e) (termValue b e)
  have hF := read_positive_factor v C e
  have hFN : 0 < termValue (F*N) e := by rw [eval_mul]; exact Nat.mul_pos hF hN
  obtain ⟨hS,_,height⟩ := read_selected_mesh J (F*N) M (F*a) b e hFN hM
  have ht := OneSidedHorizontalMesh.height_mem (termValue J e : ℝ) hM hb
  have tlo : (termValue (sizeBase y h) e : ℝ) ≤ t :=
    (show (termValue (sizeBase y h) e : ℝ) ≤ termValue J e from Nat.cast_le.2 hJ).trans ht.1
  have base := mesh_bound y h q ordinal J k H S L U A B D e t η hh hS hA hB hD height.symm tlo ht.2 hη hηD
  have hOld : 1 ≤ termValue (meshDenominator N M) e := by
    simp only [meshDenominator,eval_mul,eval_numeral]
    exact Nat.mul_pos (Nat.mul_pos (by decide) hN) hM
  have sEq : termValue S e = termValue F e*termValue (meshDenominator N M) e := by
    simp only [S,meshDenominator,eval_mul,eval_numeral]; ring
  have hScale : termValue F e ≤ termValue S e := by
    rw [sEq]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (termValue F e) hOld
  have pay := naturalTerms_sound (sampling_precision_power (Γ := []) v C) e (by simp)
  have integer : termValue C e*2^termValue v e ≤ termValue F e := by
    simpa only [F,meshFactor,holds_le,eval_mul,eval_pw,eval_two] using pay
  change (errorBudgets y h q ordinal J k H S L U A B e t η).1 ≤ _
  refine base.trans ?_
  rw [div_le_div_iff₀ (Nat.cast_pos.2 hS) (by positivity),_root_.one_mul]
  exact_mod_cast integer.trans hScale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedSelectedMeshSchedule
