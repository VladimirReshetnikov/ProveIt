import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalFiniteAverage
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalForbiddenHeight
import IPRADerivations.Foundations.IntervalCover

/-! # Clearance count on the original report height grid -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalClearanceCount

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB inst2_sgB)
open LeanProofs.IPRA.Signum (sg sg_succ)
open LeanProofs.IPRA.Common (congrSg)
open RetainedSelectedMeshSchedule (reportHeightDivisions safetyDenominator)
open RetainedHorizontalContourClearance (heightGuard rootGapDenominator)
open RetainedHorizontalForbiddenHeight (radiusSteps signedGap forbidden forbiddenBit subst_forbiddenBit
  forbidden_bit_one_iff height_divisions_factor countBody countData count_body_at forbiddenCount forbidden_count_bound
  subst_reportHeightDivisions subst_safetyDenominator)
open RetainedHorizontalMarkSearch (clearanceBit clearance_bit_reflect eligible findMark)
open RetainedHorizontalFiniteAverage (clearBody clear_body_at clearanceCount reportLimit scoreMass
  find_mark_of_finite_average)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def badMatrix : PTm 3 :=
  let J := fstT (var 2)
  let R := sndT (var 2)
  let r := entry R (var 1)
  sg (forbiddenBit J R (var 0) r true) + sg (forbiddenBit J R (var 0) r false)

private theorem bad_cell_at (J R b i : PTm n) :
    Γ ⊢[PRAAx] inst3 badMatrix b i (pairT J R) ≐
      sg (forbiddenBit J R b (entry R i) true) + sg (forbiddenBit J R b (entry R i) false) := by
  simp only [badMatrix, inst3, PTm.subst_add, sg, PTm.subst_monus, PTm.subst_succ,
    PTm.subst_zero, subst_forbiddenBit, subst_fstT, subst_sndT, subst_entry, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have side (top : Bool) : Γ ⊢[PRAAx]
      forbiddenBit (fstT (pairT J R)) (sndT (pairT J R)) b (entry (sndT (pairT J R)) i) top ≐
      forbiddenBit J R b (entry R i) top := by
    have e : Γ ⊢[PRAAx] entry (sndT (pairT J R)) i ≐ entry R i :=
      by ipra_congr (entry (var 0) (var 1) : PTm 2)
        with [snd_pair J R, .eqRefl i] using [subst_entry]
    ipra_congr (forbiddenBit (var 0) (var 1) (var 2) (var 3) top : PTm 4)
      with [fst_pair J R, snd_pair J R, .eqRefl b, e] using [subst_forbiddenBit]
  exact congrAdd (congrSg (side true)) (congrSg (side false))

private theorem bad_column_at (J R i : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (colB badMatrix)) (succ (reportHeightDivisions R)) (pairT i (pairT J R)) ≐
      forbiddenCount J R (entry R i) true + forbiddenCount J R (entry R i) false := by
  let T := succ (reportHeightDivisions R)
  let d := countData J R (entry R i)
  refine (sum_congr_bounded (colB badMatrix) (addBody (sgB (countBody true)) (sgB (countBody false)))
    (pairT i (pairT J R)) d T (.allI (.impI ?_))).eqTrans (sum_add _ _ T d)
  let s (t : PTm n) := Syn.shift t
  let x : PTm (n+1) := var 0
  let Δ := lt x (Syn.shift T) :: Γ.map Fm.shift
  rw [show Syn.shift (pairT i (pairT J R)) = pairT (s i) (pairT (s J) (s R)) by simp [s,Syn.shift],
    show Syn.shift d = countData (s J) (s R) (entry (s R) (s i)) by
      simp only [s,d,countData,Syn.shift,subst_pairT,subst_entry],
    inst2_colB, inst2_addBody, inst2_sgB, inst2_sgB]
  have cell := (congrInst3 badMatrix (.eqRefl x) (fst_pair (Γ := Δ) (s i) (pairT (s J) (s R)))
    (snd_pair (s i) (pairT (s J) (s R)))).eqTrans (bad_cell_at (s J) (s R) x (s i))
  exact cell.eqTrans (congrAdd
    (congrSg (count_body_at (s J) (s R) x (entry (s R) (s i)) true).eqSymm)
    (congrSg (count_body_at (s J) (s R) x (entry (s R) (s i)) false).eqSymm))

private def badBody : PTm 2 := sg (oB badMatrix)

private def badCount (J R : PTm n) : PTm n :=
  ap2 (sumF badBody) (succ (reportHeightDivisions R)) (pairT (length R) (pairT J R))

private theorem bad_count_bound (J R : PTm n) :
    Γ ⊢[PRAAx] le (badCount J R) (length R*(num 4*radiusSteps R)) := by
  let T := succ (reportHeightDivisions R)
  let P := length R
  let x := pairT J R
  refine le_trans (LeanProofs.IPRA.Foundations.IntervalCover.union_le badMatrix T P x) ?_
  refine sum_le_uniform_bound (pB badMatrix) (.allI (.impI ?_))
  let s (t : PTm n) := Syn.shift t
  rw [show Syn.shift (pairT T x) = pairT (succ (reportHeightDivisions (s R))) (pairT (s J) (s R)) by
        simp only [s,T,x,Syn.shift,subst_pairT,PTm.subst_succ,subst_reportHeightDivisions]]
  let Δ := lt (var 0) (Syn.shift P) :: Γ.map Fm.shift
  have col := (pB_at (Γ := Δ) badMatrix (var 0) (succ (reportHeightDivisions (s R))) (pairT (s J) (s R))).eqTrans
    (bad_column_at (s J) (s R) (var 0))
  have bound := add_le_add₂ (forbidden_count_bound (Γ := Δ) (s J) (s R) (entry (s R) (var 0)) true)
    (forbidden_count_bound (s J) (s R) (entry (s R) (var 0)) false)
  refine le_congr col.eqSymm ?_ bound
  simp only [s, Syn.shift, radiusSteps, PTm.subst_mul, PTm.subst_succ, PTm.subst_num, subst_length]
  ipra_ring

private def badRow (J R b : PTm n) : PTm n :=
  ap2 (sumF (rowB badMatrix)) (length R) (pairT b (pairT J R))

private theorem bad_body_at (J R b : PTm n) :
    Γ ⊢[PRAAx] inst2 badBody b (pairT (length R) (pairT J R)) ≐ sg (badRow J R b) := by
  have e : inst2 badBody b (pairT (length R) (pairT J R)) =
      sg (inst2 (oB badMatrix) b (pairT (length R) (pairT J R))) := by
    simp [inst2,badBody,sg]
  rw [e]
  exact congrSg (oB_at badMatrix b (length R) (pairT J R))

private theorem guard_of_bad_row_zero (J R b : PTm n) (top : Bool)
    (h : Γ ⊢[PRAAx] badRow J R b ≐ zero) :
    let M := reportHeightDivisions R
    let U := J*M+b
    Γ ⊢[PRAAx] heightGuard R M (if top then U else zero) (if top then zero else U) one
      (safetyDenominator R) := by
  refine .allI (.impI ?_)
  let s (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (s R)) :: Γ.map Fm.shift
  have hz : Δ ⊢[PRAAx] badRow (s J) (s R) (s b) ≐ zero := by
    simpa only [Δ,s,badRow,Fm.shift,Fm.subst_eq,subst_ap2,subst_pairT,subst_length,PTm.subst_zero,
      Syn.shift] using h.shift.wk
  have cell := sum_zero_elim (rowB badMatrix) hz (Prf.hyp0 : Δ ⊢[PRAAx] lt i (length (s R)))
  rw [inst2_rowB] at cell
  have e := (bad_cell_at (s J) (s R) (s b) i).eqSymm.eqTrans
    ((congrInst3 badMatrix (fst_pair _ _) (.eqRefl i) (snd_pair _ _)).eqSymm.eqTrans cell)
  have z : Δ ⊢[PRAAx] sg (forbiddenBit (s J) (s R) (s b) (entry (s R) i) top) ≐ zero := by
    cases top
    · exact Common.add_eq_zero_right e
    · exact Common.add_eq_zero_left e
  let r := entry (s R) i
  let a := one*rootGapDenominator (reportHeightDivisions (s R)) r
  let c := safetyDenominator (s R)*signedGap (s J) (s R) (s b) r top
  have paid : Δ ⊢[PRAAx] le a c := by
    refine .orE (lt_or_le c a) ?_ Prf.hyp0
    have flag := (forbidden_bit_one_iff (Γ := Δ) (s J) (s R) (s b) r top).wk.iffMpr Prf.hyp0
    exact succ_ne_zero' _ ((sg_succ zero).eqSymm.eqTrans ((congrSg flag).eqSymm.eqTrans z.wk))
  cases top <;> simpa only [Δ,s,i,a,c,r,signedGap,Bool.false_eq_true,if_false,if_true,Syn.shift,
    subst_reportHeightDivisions,subst_safetyDenominator,PTm.subst_add,PTm.subst_mul,
    one,PTm.subst_succ,PTm.subst_zero] using paid

private theorem one_le_clear_or_bad (J R b : PTm n) :
    Γ ⊢[PRAAx] le one (clearanceBit J R b + sg (badRow J R b)) := by
  refine .orE (Common.sg_zero_or_one (badRow J R b)) ?_ ?_
  · have h := LeanProofs.IPRA.AnalyticNumberTheory.PhiDivides.sg_zero_inv
      (Prf.hyp0 : (sg (badRow J R b) ≐ zero) :: Γ ⊢[PRAAx] sg (badRow J R b) ≐ zero)
    have good := (clearance_bit_reflect J R b).iffMpr
      (.andI (guard_of_bad_row_zero J R b true h) (guard_of_bad_row_zero J R b false h))
    exact le_congr (.eqRefl _) ((congrAdd good Prf.hyp0).eqTrans (add_zero _)).eqSymm (le_refl one)
  · exact le_congr (zero_add one) (congrAdd (.eqRefl _) Prf.hyp0).eqSymm
      (add_le_add_right one (zero_le (clearanceBit J R b)))

/-- At most four safety radii in mesh units per returned occurrence are
lost from the original pair of horizontal guard checks. -/
theorem clearance_count_lower (J R : PTm n) :
    Γ ⊢[PRAAx] le (succ (reportHeightDivisions R))
      (clearanceCount J R+length R*(num 4*radiusSteps R)) := by
  let T := succ (reportHeightDivisions R)
  let x := pairT J R
  let y := pairT (length R) x
  let absent : PTm 2 := monus one clearBody
  have read_absent {k : ℕ} (b d : PTm k) :
      inst2 absent b d = monus one (inst2 clearBody b d) := by
    simp only [absent, inst2, PTm.subst_monus, one, PTm.subst_succ, PTm.subst_zero]
  have partition : Γ ⊢[PRAAx] le T
      (clearanceCount J R + ap2 (sumF absent) T x) := by
    have h : Γ ⊢[PRAAx] le T (ap2 (sumF (addBody clearBody absent)) T x) := by
      refine le_sum_of_one_le _ (.allI (.impI ?_))
      rw [inst2_addBody, read_absent]
      exact Common.le_add_monus one _
    exact le_congr (.eqRefl _) (sum_add clearBody absent T x) h
  have charge : Γ ⊢[PRAAx] le (ap2 (sumF absent) T x) (badCount J R) := by
    refine sum_le_params absent badBody x y T (.allI (.impI ?_))
    let s (t : PTm n) := Syn.shift t
    rw [show Syn.shift x = pairT (s J) (s R) by simp [s,x,Syn.shift],
      show Syn.shift y = pairT (length (s R)) (pairT (s J) (s R)) by simp [s,x,y,Syn.shift],
      read_absent]
    exact le_congr (congrMonus (.eqRefl _) (clear_body_at (s J) (s R) (var 0))).eqSymm
      (bad_body_at (s J) (s R) (var 0)).eqSymm
      (Order.monus_le_of_le_add (one_le_clear_or_bad (s J) (s R) (var 0)))
  exact le_trans partition (add_le_add_left (clearanceCount J R)
    (le_trans charge (bad_count_bound J R)))


/-- More than 255 of every 256 original height marks satisfy both
horizontal clearance checks. -/
theorem clearance_count_ratio (J R : PTm n) :
    Γ ⊢[PRAAx] lt (num 255*succ (reportHeightDivisions R)) (num 256*clearanceCount J R) := by
  let M := reportHeightDivisions R
  let C := clearanceCount J R
  let K := radiusSteps R
  let L := length R
  have lost : Γ ⊢[PRAAx] le (num 256*(L*(num 4*K))) M :=
    le_congr (by ipra_ring) (height_divisions_factor R).eqSymm
      (mul_le_mul_right K (mul_le_mul_left (num 1024) (le_succ_self L)))
  have scaled : Γ ⊢[PRAAx] le (num 256*succ M) (num 256*C+M) := by
    have h := mul_le_mul_left (num 256) (clearance_count_lower (Γ := Γ) J R)
    exact le_trans (le_congr (.eqRefl _) (by ipra_ring) h) (add_le_add_left (num 256*C) lost)
  have h : Γ ⊢[PRAAx] le (succ (num 255*succ M)+M) (num 256*C+M) :=
    le_congr (by ipra_ring) (.eqRefl _) scaled
  exact le_of_add_le_add_right h

/-- A bound on the score mass over all prescribed marks suffices for
the original search. Both horizontal clearance checks are automatic in
the count used to prove this implication. -/
theorem find_mark_of_scaled_score_mass (q J R a c : PTm n)
    (h : Γ ⊢[PRAAx] lt (num 256*scoreMass q J R a c)
      (num 255*succ (reportHeightDivisions R)*succ (reportLimit q J R))) :
    let b := findMark q J R a c
    Γ ⊢[PRAAx] le b (reportHeightDivisions R) ⋏ eligible q J R a c b := by
  apply find_mark_of_finite_average
  apply Order.lt_of_mul_lt_mul_left (c := num 256)
  have reserve := mul_le_mul_right (succ (reportLimit q J R))
    (le_of_lt (clearance_count_ratio (Γ := Γ) J R))
  exact lt_of_lt_of_le h (le_congr (.eqRefl _) (by ipra_ring) reserve)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalClearanceCount
