import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftForbiddenAbscissa
import IPRADerivations.Foundations.IntervalCover

/-!
# Clearance on the prescribed left abscissa mesh

The union of all forbidden bands loses at most one sixty-fourth of the
prescribed mesh intervals. Bounded search therefore finds a mark whose
real guard holds on the actual common rectangle mesh.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftClearanceCount

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.BoundedReflection
  (sgB inst2_sgB exB wit ex_cases ex_elim ex_none one_ne_zero eq_of_eqb)
open LeanProofs.IPRA.Signum (sg sg_zero)
open LeanProofs.IPRA.Common (congrSg)
open RetainedSelectedMeshSchedule (reportLeftDivisions reportHeightDivisions safetyDenominator)
open RetainedRectangleMeshCap (sizeBase)
open RetainedHorizontalForbiddenHeight (subst_safetyDenominator)
open RetainedRectangleRootSelection (meshDenominator leftNumerator)
open RetainedVerticalContourClearance (realGuard)
open RetainedLeftForbiddenAbscissa
  (bandBit bandBody bandData bandCount subst_bandData subst_bandBit band_body_at
   report_forbidden_count_scaled clearAt common_guard_of_clear)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def data (J R N : PTm n) : PTm n := pairT (pairT J R) N

ipra_subst data

private def badMatrix : PTm 3 :=
  let d := fstT (var 2)
  let R := sndT d
  sg (bandBit (fstT d) (sndT (var 2)) (entry R (var 1)) (safetyDenominator R) (var 0))

private theorem bad_at (J R N b i : PTm n) :
    Γ ⊢[PRAAx] inst3 badMatrix b i (data J R N) ≐
      sg (bandBit J N (entry R i) (safetyDenominator R) b) := by
  simp only [badMatrix, inst3, sg, subst_bandBit, subst_fstT, subst_sndT, subst_entry,
    subst_safetyDenominator, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have p := fst_pair (Γ := Γ) (pairT J R) N
  apply congrSg
  ipra_congr (bandBit (var 0) (var 1) (entry (var 2) (var 3)) (safetyDenominator (var 2)) (var 4) : PTm 5)
    with [p.fstE, snd_pair (pairT J R) N, p.sndE, .eqRefl i, .eqRefl b]
    using [data, subst_bandBit, subst_safetyDenominator]

private theorem column_count (J R N i : PTm n) :
    Γ ⊢[PRAAx] inst2 (pB badMatrix) i (pairT (succ N) (data J R N)) ≐
      bandCount J N (entry R i) (safetyDenominator R) := by
  let x := data J R N
  let y := bandData J N (entry R i) (safetyDenominator R)
  refine (pB_at badMatrix i (succ N) x).eqTrans ?_
  refine sum_congr_bounded (colB badMatrix) (sgB bandBody) (pairT i x) y (succ N) (.allI (.impI ?_))
  let s (t : PTm n) := Syn.shift t
  let Δ := lt (var 0) (s (succ N)) :: Γ.map Fm.shift
  let X := data (s J) (s R) (s N)
  have cell : Δ ⊢[PRAAx] inst2 (colB badMatrix) (var 0) (pairT (s i) X) ≐
      sg (bandBit (s J) (s N) (entry (s R) (s i)) (safetyDenominator (s R)) (var 0)) := by
    rw [inst2_colB]
    exact (congrInst3 badMatrix (.eqRefl _) (fst_pair _ _) (snd_pair _ _)).eqTrans
      (bad_at (s J) (s R) (s N) (var 0) (s i))
  rw [inst2_sgB]
  simpa only [s, Δ, X, x, y, Syn.shift, subst_pairT, subst_data, subst_bandData,
    subst_entry, subst_safetyDenominator] using cell.eqTrans (congrSg
      (band_body_at (s J) (s N) (entry (s R) (s i)) (safetyDenominator (s R)) (var 0))).eqSymm

/-- The bit indicating that at least one root excludes the given mark. -/
def badBody : PTm 2 := sg (oB badMatrix)

def badData (J R N : PTm n) : PTm n := pairT (length R) (data J R N)

ipra_subst badData [subst_length, subst_data]

def badCount (J R N : PTm n) : PTm n :=
  ap2 (sumF badBody) (succ N) (badData J R N)

private theorem bad_count_le (J R N W : PTm n)
    (perRoot : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (length R)) ⟶
      le (bandCount (Syn.shift J) (Syn.shift N) (entry (Syn.shift R) (var 0))
        (safetyDenominator (Syn.shift R))) (Syn.shift W))) :
    Γ ⊢[PRAAx] le (badCount J R N) (length R*W) := by
  refine le_trans (LeanProofs.IPRA.Foundations.IntervalCover.union_le badMatrix (succ N) (length R)
    (data J R N)) ?_
  refine sum_le_uniform_bound (pB badMatrix) (.allI (.impI ?_))
  let s (t : PTm n) := Syn.shift t
  let Δ := lt (var 0) (s (length R)) :: Γ.map Fm.shift
  have term := column_count (Γ := Δ) (s J) (s R) (s N) (var 0)
  have localBound := perRoot.allOpen.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (s (length R)))
  simpa only [s, Δ, Syn.shift, subst_pairT, PTm.subst_succ, subst_data] using
    le_congr term.eqSymm (.eqRefl _) localBound

private def scale (R J y h : PTm n) : PTm n :=
  safetyDenominator R*(num 10000*(J+num 2)*pw (sizeBase y h) (num 2)*succ (length R))

ipra_subst scale [subst_safetyDenominator, PTm.subst_num, subst_length, sizeBase, pw]

private theorem divisions_factor (R J y h : PTm n) :
    Γ ⊢[PRAAx] reportLeftDivisions R J y h ≐ safetyDenominator R*scale R J y h := by
  unfold reportLeftDivisions scale
  exact (congrMul (Common.pw_two _) (.eqRefl _)).eqTrans (mul_assoc _ _ _)

private theorem safety_positive (R : PTm n) : Γ ⊢[PRAAx] le one (safetyDenominator R) :=
  Common.one_le_mul _ _ (Common.one_le_succ (num 1023)) (Common.one_le_succ _)

private theorem length_le_scale (R J y h : PTm n) :
    Γ ⊢[PRAAx] le (length R) (scale R J y h) := by
  let L := length R
  let G := safetyDenominator R
  have j : Γ ⊢[PRAAx] le one (J+num 2) :=
    le_trans Common.one_le_two (le_add_left (num 2) J)
  have power := pw_one_le (Γ := Γ) (Common.one_le_succ (y+h)) (num 2)
  have F : Γ ⊢[PRAAx] le one (num 10000*(J+num 2)*pw (sizeBase y h) (num 2)*succ L) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_mul _ _
      (Common.one_le_succ (num 9999)) j) power) (Common.one_le_succ L)
  have lG : Γ ⊢[PRAAx] le L G :=
    le_trans (le_succ_self L) (le_congr (one_mul _) (.eqRefl _)
      (mul_le_mul_right (succ L) (Common.one_le_succ (num 1023))))
  exact le_trans lG (le_congr (Common.mul_one_right G) (.eqRefl _) (mul_le_mul_left G F))

private theorem report_column_le (J R y h r : PTm n) :
    Γ ⊢[PRAAx] le (bandCount J (reportLeftDivisions R J y h) r (safetyDenominator R))
      (num 16*scale R J y h+one) := by
  apply Common.mul_cancel_le (safety_positive R)
  exact le_congr (.eqRefl _) ((congrAdd (congrMul (.eqRefl _) (divisions_factor R J y h))
    (.eqRefl _)).eqTrans (by ipra_ring)) (report_forbidden_count_scaled J R y h r)

ipra_subst reportLeftDivisions [subst_safetyDenominator, PTm.subst_num, subst_length, sizeBase, pw]

/-- The union of the original real-guard exclusions loses at most one
sixty-fourth of the prescribed number of left mesh intervals. -/
theorem report_bad_count_scaled (J R y h : PTm n) :
    let N := reportLeftDivisions R J y h
    Γ ⊢[PRAAx] le (num 64*badCount J R N) N := by
  intro N
  let L := length R
  let A := scale R J y h
  let W := num 16*A+one
  have count : Γ ⊢[PRAAx] le (badCount J R N) (L*W) := by
    refine bad_count_le J R N W (.allI (.impI ?_))
    let s (t : PTm n) := Syn.shift t
    simpa only [N, A, W, s, Syn.shift, subst_scale, subst_reportLeftDivisions, PTm.subst_num,
      PTm.subst_add, PTm.subst_mul, PTm.subst_succ, PTm.subst_zero, one] using
      report_column_le (s J) (s R) (s y) (s h) (entry (s R) (var 0))
  refine le_trans (mul_le_mul_left (num 64) count) ?_
  have big : Γ ⊢[PRAAx] le (num 64*L) (num 1024*A) :=
    Common.mul_le_mul (le_congr (.eqRefl _) (by ipra_ring) (le_add_right (num 64) (num 960)))
      (length_le_scale R J y h)
  have result := add_le_add_left ((num 1024*L)*A) big
  exact le_congr (by dsimp only [W]; ipra_ring)
    ((by dsimp only [L, safetyDenominator]; ipra_ring :
      Γ ⊢[PRAAx] (num 1024*L)*A+num 1024*A ≐ safetyDenominator R*A).eqTrans
        (divisions_factor R J y h).eqSymm) result

private def badRow (J R N b : PTm n) : PTm n :=
  ap2 (sumF (rowB badMatrix)) (length R) (pairT b (data J R N))

private def clearBody : PTm 2 := eqb (oB badMatrix) zero

private theorem bad_body_at (J R N b : PTm n) :
    Γ ⊢[PRAAx] inst2 badBody b (pairT (length R) (data J R N)) ≐ sg (badRow J R N b) := by
  have e : inst2 badBody b (pairT (length R) (data J R N)) =
      sg (inst2 (oB badMatrix) b (pairT (length R) (data J R N))) := by simp [inst2, badBody, sg]
  rw [e]
  exact congrSg (oB_at badMatrix b (length R) (data J R N))

private theorem clear_body_at (J R N b : PTm n) :
    Γ ⊢[PRAAx] inst2 clearBody b (pairT (length R) (data J R N)) ≐ eqb (badRow J R N b) zero := by
  have e : inst2 clearBody b (pairT (length R) (data J R N)) =
      eqb (inst2 (oB badMatrix) b (pairT (length R) (data J R N))) zero := by simp [inst2, clearBody, eqb]
  rw [e]
  ipra_congr (eqb (var 0) zero : PTm 1) with [oB_at badMatrix b (length R) (data J R N)] using [eqb, badRow, one]

private theorem clear_of_row_zero (J R N b : PTm n) (hz : Γ ⊢[PRAAx] badRow J R N b ≐ zero) :
    Γ ⊢[PRAAx] clearAt J R N b := by
  refine .allI (.impI ?_)
  let s (t : PTm n) := Syn.shift t
  let Δ := lt (var 0) (length (s R)) :: Γ.map Fm.shift
  have zeroRow : Δ ⊢[PRAAx] badRow (s J) (s R) (s N) (s b) ≐ zero := by
    simpa only [Δ, s, badRow, Fm.shift, Fm.subst_eq, subst_ap2, subst_pairT, subst_length,
      subst_data, PTm.subst_zero, Syn.shift] using hz.shift.wk
  have cell := sum_zero_elim (rowB badMatrix) zeroRow (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (length (s R)))
  rw [inst2_rowB] at cell
  exact LeanProofs.IPRA.AnalyticNumberTheory.PhiDivides.sg_zero_inv
    ((bad_at (s J) (s R) (s N) (s b) (var 0)).eqSymm.eqTrans
      ((congrInst3 badMatrix (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqSymm.eqTrans cell))

theorem bad_bit_cases (J R N b : PTm n) :
    Γ ⊢[PRAAx] (inst2 badBody b (badData J R N) ≐ zero) ⋎
      (inst2 badBody b (badData J R N) ≐ one) := by
  let a := inst2 badBody b (badData J R N)
  let e : Γ ⊢[PRAAx] a ≐ sg (badRow J R N b) := bad_body_at J R N b
  exact .orE (Common.sg_zero_or_one (badRow J R N b))
    (.orI₁ (e.wk.eqTrans Prf.hyp0)) (.orI₂ (e.wk.eqTrans Prf.hyp0))

theorem guard_of_bad_bit_zero (J R N M b : PTm n)
    (h : Γ ⊢[PRAAx] inst2 badBody b (badData J R N) ≐ zero) :
    Γ ⊢[PRAAx] realGuard R J (leftNumerator N M b) (meshDenominator N M) one (safetyDenominator R) := by
  have rowZero := LeanProofs.IPRA.AnalyticNumberTheory.PhiDivides.sg_zero_inv
    ((bad_body_at J R N b).eqSymm.eqTrans h)
  exact common_guard_of_clear J R N M b (clear_of_row_zero J R N b rowZero)

/-- The first fully clear mark on the prescribed left abscissa mesh. -/
def findClear (J R N : PTm n) : PTm n :=
  wit clearBody (succ N) (pairT (length R) (data J R N))

theorem find_clear_on_report_mesh (J R y h : PTm n) :
    let N := reportLeftDivisions R J y h
    let a := findClear J R N
    Γ ⊢[PRAAx] le a N ⋏ realGuard R J (leftNumerator N (reportHeightDivisions R) a)
      (meshDenominator N (reportHeightDivisions R)) one (safetyDenominator R) := by
  intro N a
  let x := pairT (length R) (data J R N)
  have lost : Γ ⊢[PRAAx] le (badCount J R N) N :=
    le_trans (le_congr (one_mul _) (.eqRefl _)
      (mul_le_mul_right (badCount J R N) (Common.one_le_succ (num 63))))
      (report_bad_count_scaled J R y h)
  have hit : Γ ⊢[PRAAx] exB clearBody (succ N) x ≐ one := by
    refine .orE (ex_cases clearBody (succ N) x) ?_ Prf.hyp0
    let Δ := (exB clearBody (succ N) x ≐ zero) :: Γ
    have allBad : Δ ⊢[PRAAx] badCount J R N ≐ succ N := by
      refine (sum_congr_bounded badBody (one : PTm 2) x x (succ N) (.allI (.impI ?_))).eqTrans (sum_one_body _ _)
      let s (t : PTm n) := Syn.shift t
      let Θ := lt (var 0) (s (succ N)) :: Δ.map Fm.shift
      have hx : s x = pairT (length (s R)) (data (s J) (s R) (s N)) := by
        simp only [s, x, Syn.shift, subst_pairT, subst_length, subst_data]
      have h0 : Θ ⊢[PRAAx] exB clearBody (succ (s N)) (s x) ≐ zero := by
        simpa only [Θ, s, Fm.shift, Fm.subst_eq, Syn.shift, subst_ap2, PTm.subst_succ,
          PTm.subst_zero, PTm.subst_monus, one, LeanProofs.IPRA.Foundations.BoundedReflection.exB] using
          (Prf.hyp0 : Δ ⊢[PRAAx] exB clearBody (succ N) x ≐ zero).shift.wk
      have hclear := ex_none clearBody h0 (Prf.hyp0 : Θ ⊢[PRAAx] lt (var 0) (s (succ N)))
      rw [hx] at hclear
      have cleared := (clear_body_at (Γ := Θ) (s J) (s R) (s N) (var 0)).eqSymm.eqTrans hclear
      let row := badRow (s J) (s R) (s N) (var 0)
      have positive : Θ ⊢[PRAAx] lt zero row := by
        refine .orE (lt_or_le zero row) Prf.hyp0 ?_
        exact one_ne_zero _ ((eqb_of_eq (le_antisymm Prf.hyp0 (zero_le row))).eqSymm.eqTrans cleared.wk)
      have oneRow := (bad_body_at (Γ := Θ) (s J) (s R) (s N) (var 0)).eqTrans (Common.sg_of_one_le positive)
      rw [show Syn.shift x = _ from hx]
      simpa only [inst2, one, PTm.subst_succ, PTm.subst_zero] using oneRow
    exact lt_irrefl N _ (le_congr allBad (.eqRefl _) lost.wk)
  have selected := ex_elim clearBody hit
  have nz := Order.ne_zero_congr (clear_body_at J R N a) selected.andE₂
  have hz : Γ ⊢[PRAAx] badRow J R N a ≐ zero :=
    .orE (Common.eqb_zero_or_one _ _) (.botE _ (.impE nz.wk Prf.hyp0)) (eq_of_eqb Prf.hyp0)
  exact .andI (Order.le_of_lt_succ selected.andE₁)
    (common_guard_of_clear J R N _ a (clear_of_row_zero J R N a hz))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftClearanceCount
