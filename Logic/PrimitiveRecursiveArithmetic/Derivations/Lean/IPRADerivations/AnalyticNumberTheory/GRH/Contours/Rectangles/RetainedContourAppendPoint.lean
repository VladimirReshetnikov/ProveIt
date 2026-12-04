import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedScheduledContourResidual

/-! Extend exact contour guards by one designated occurrence. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedContourAppendPoint

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (append subst_append append_length append_left append_right
  length subst_length entry_congr)
open GaussianRationalHorner (canonical subst_canonical canonical_congr)
open GaussianRationalL1 (rawDen subst_rawDen subst_rawGaussian)
open GaussianRationalSyntheticDivision (canonicalCoefficients subst_canonicalCoefficients canonical_coefficient_at)
open RetainedHorizontalContourClearance (heightGuard subst_heightGuard height_guard_at
  rootGapDenominator subst_rootGapDenominator rootGapNumerator subst_rootGapNumerator)
open RetainedInteriorCommonMesh (commonDenominator)
open RetainedInteriorRootSquare (realPositive realNegative)
open RetainedRectangleRootSelection (crossingBit subst_crossingBit)
open RetainedRightCrossingSeparation (right_clearance_of_ne root_denominator_le_common)
open RetainedScheduledContourResidual (crossedRightClearance subst_commonDenominator)
open RetainedVerticalContourClearance (realGuard subst_realGuard real_guard_at realGapNumerator subst_realGapNumerator)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def single (P : PTm n) : PTm n := sequence (var 1) one P
ipra_subst single [subst_sequence]

/-- Preserve every original occurrence and add one final point. -/
def appendPoint (R P : PTm n) : PTm n := append R (single P)
ipra_subst appendPoint [subst_append, subst_single]

private theorem single_length (P : PTm n) : Γ ⊢[PRAAx] length (single P) ≐ one :=
  sequence_length _ _ _

theorem append_point_length (R P : PTm n) : Γ ⊢[PRAAx] length (appendPoint R P) ≐ succ (length R) :=
  (append_length R (single P)).eqTrans
    ((congrAdd (.eqRefl _) (single_length P)).eqTrans (by ipra_ring))

theorem append_point_last (R P : PTm n) : Γ ⊢[PRAAx] entry (appendPoint R P) (length R) ≐ P := by
  have atZero : Γ ⊢[PRAAx] lt zero one := zero_lt_succ zero
  have live : Γ ⊢[PRAAx] lt zero (length (single P)) :=
    lt_congr (.eqRefl zero) (single_length P).eqSymm atZero
  have last : Γ ⊢[PRAAx] entry (appendPoint R P) (length R+zero) ≐ entry (single P) zero :=
    append_right (a := R) live
  have read : Γ ⊢[PRAAx] entry (single P) zero ≐ P := by
    have decoded := sequence_decode (var 1) (x := P) atZero
    simpa only [single,inst2,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero] using decoded
  exact (entry_congr (.eqRefl (appendPoint R P)) (add_zero (length R)).eqSymm).eqTrans (last.eqTrans read)

/-- Each extended occurrence is either an original index in its
unchanged order or the designated point. -/
theorem append_point_cases (R P i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length (appendPoint R P))) :
    Γ ⊢[PRAAx] (lt i (length R) ⋏ (entry (appendPoint R P) i ≐ entry R i)) ⋎ (entry (appendPoint R P) i ≐ P) := by
  have bound := Order.le_of_lt_succ (lt_congr (.eqRefl _) (append_point_length R P) hi)
  refine .orE (lt_or_le i (length R)) (.orI₁ (.andI .hyp0 (append_left .hyp0))) (.orI₂ ?_)
  have e := le_antisymm bound.wk Prf.hyp0
  exact (entry_congr (.eqRefl _) e).eqTrans (append_point_last R P).wk

theorem append_point_canonical (R P : PTm n) (hR : Γ ⊢[PRAAx] canonicalCoefficients R)
    (hP : Γ ⊢[PRAAx] canonical P) : Γ ⊢[PRAAx] canonicalCoefficients (appendPoint R P) := by
  refine .allI (.impI ?_)
  let s (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (appendPoint (s R) (s P))) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt i (length (appendPoint (s R) (s P))) := Prf.hyp0
  have canR : Δ ⊢[PRAAx] canonicalCoefficients (s R) := by
    simpa only [s,Δ,Syn.shift,Fm.shift,subst_canonicalCoefficients] using hR.shift.wk
  have canP : Δ ⊢[PRAAx] canonical (s P) := by
    simpa only [s,Δ,Syn.shift,Fm.shift,subst_canonical] using hP.shift.wk
  have cases := append_point_cases (s R) (s P) i live
  have out : Δ ⊢[PRAAx] canonical (entry (appendPoint (s R) (s P)) i) :=
    cases.orE (canonical_congr Prf.hyp0.andE₂ (canonical_coefficient_at (s R) i canR.wk Prf.hyp0.andE₁))
      (canonical_congr Prf.hyp0 canP.wk)
  simpa only [s,i,Δ,Syn.shift,subst_appendPoint] using out

private theorem height_gap_congr (S t b E r r' : PTm n) (e : Γ ⊢[PRAAx] r ≐ r')
    (h : Γ ⊢[PRAAx] le (one*rootGapDenominator S r') (E*rootGapNumerator S t b r')) :
    Γ ⊢[PRAAx] le (one*rootGapDenominator S r) (E*rootGapNumerator S t b r) := by
  have a : Γ ⊢[PRAAx] rootGapDenominator S r ≐ rootGapDenominator S r' :=
    congrMul (.eqRefl S) (by ipra_congr (rawDen (var 0) : PTm 1) with [e] using [subst_rawDen])
  have b' : Γ ⊢[PRAAx] rootGapNumerator S t b r ≐ rootGapNumerator S t b r' := by
    ipra_congr (rootGapNumerator (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl S,.eqRefl t,.eqRefl b,e] using [subst_rootGapNumerator]
  exact le_congr (congrMul (.eqRefl one) a.eqSymm) (congrMul (.eqRefl E) b'.eqSymm) h

theorem append_height_guard (R P S t b E : PTm n) (hR : Γ ⊢[PRAAx] heightGuard R S t b one E)
    (hP : Γ ⊢[PRAAx] le (one*rootGapDenominator S P) (E*rootGapNumerator S t b P)) :
    Γ ⊢[PRAAx] heightGuard (appendPoint R P) S t b one E := by
  refine .allI (.impI ?_)
  let s (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (appendPoint (s R) (s P))) :: Γ.map Fm.shift
  let r := entry (appendPoint (s R) (s P)) i
  have live : Δ ⊢[PRAAx] lt i (length (appendPoint (s R) (s P))) := Prf.hyp0
  have gR : Δ ⊢[PRAAx] heightGuard (s R) (s S) (s t) (s b) one (s E) := by
    simpa only [s,Δ,Syn.shift,Fm.shift,subst_heightGuard,one,PTm.subst_succ,PTm.subst_zero] using hR.shift.wk
  have gP : Δ ⊢[PRAAx] le (one*rootGapDenominator (s S) (s P)) (s E*rootGapNumerator (s S) (s t) (s b) (s P)) := by
    simpa only [s,Δ,Syn.shift,Fm.shift,subst_le,PTm.subst_mul,one,PTm.subst_succ,PTm.subst_zero,subst_rootGapDenominator,
      subst_rootGapNumerator] using hP.shift.wk
  have out := (append_point_cases (s R) (s P) i live).orE
    (height_gap_congr (s S) (s t) (s b) (s E) r (entry (s R) i) Prf.hyp0.andE₂
      (height_guard_at (s R) (s S) (s t) (s b) one (s E) i gR.wk Prf.hyp0.andE₁))
    (height_gap_congr (s S) (s t) (s b) (s E) r (s P) Prf.hyp0 gP.wk)
  simpa only [s,i,Δ,r,Syn.shift,subst_appendPoint,one,PTm.subst_succ,PTm.subst_zero] using out

private theorem real_gap_congr (J X S E r r' : PTm n) (e : Γ ⊢[PRAAx] r ≐ r')
    (h : Γ ⊢[PRAAx] le (one*rootGapDenominator S r') (E*realGapNumerator J X S r')) :
    Γ ⊢[PRAAx] le (one*rootGapDenominator S r) (E*realGapNumerator J X S r) := by
  have a : Γ ⊢[PRAAx] rootGapDenominator S r ≐ rootGapDenominator S r' :=
    congrMul (.eqRefl S) (by ipra_congr (rawDen (var 0) : PTm 1) with [e] using [subst_rawDen])
  have b : Γ ⊢[PRAAx] realGapNumerator J X S r ≐ realGapNumerator J X S r' := by
    ipra_congr (realGapNumerator (var 0) (var 1) (var 2) (var 3) : PTm 4)
      with [.eqRefl J,.eqRefl X,.eqRefl S,e] using [subst_realGapNumerator]
  exact le_congr (congrMul (.eqRefl one) a.eqSymm) (congrMul (.eqRefl E) b.eqSymm) h

theorem append_real_guard (R P J X S E : PTm n) (hR : Γ ⊢[PRAAx] realGuard R J X S one E)
    (hP : Γ ⊢[PRAAx] le (one*rootGapDenominator S P) (E*realGapNumerator J X S P)) :
    Γ ⊢[PRAAx] realGuard (appendPoint R P) J X S one E := by
  refine .allI (.impI ?_)
  let s (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (appendPoint (s R) (s P))) :: Γ.map Fm.shift
  let r := entry (appendPoint (s R) (s P)) i
  have live : Δ ⊢[PRAAx] lt i (length (appendPoint (s R) (s P))) := Prf.hyp0
  have gR : Δ ⊢[PRAAx] realGuard (s R) (s J) (s X) (s S) one (s E) := by
    simpa only [s,Δ,Syn.shift,Fm.shift,subst_realGuard,one,PTm.subst_succ,PTm.subst_zero] using hR.shift.wk
  have gP : Δ ⊢[PRAAx] le (one*rootGapDenominator (s S) (s P)) (s E*realGapNumerator (s J) (s X) (s S) (s P)) := by
    simpa only [s,Δ,Syn.shift,Fm.shift,subst_le,PTm.subst_mul,one,PTm.subst_succ,PTm.subst_zero,subst_rootGapDenominator,
      subst_realGapNumerator] using hP.shift.wk
  have out := (append_point_cases (s R) (s P) i live).orE
    (real_gap_congr (s J) (s X) (s S) (s E) r (entry (s R) i) Prf.hyp0.andE₂
      (real_guard_at (s R) (s J) (s X) (s S) one (s E) i gR.wk Prf.hyp0.andE₁))
    (real_gap_congr (s J) (s X) (s S) (s E) r (s P) Prf.hyp0 gP.wk)
  simpa only [s,i,Δ,r,Syn.shift,subst_appendPoint,one,PTm.subst_succ,PTm.subst_zero] using out

private theorem subst_realPositive {m : ℕ} (σ : Fin n → PTm m) (J r : PTm n) :
    Syn.subst σ (realPositive J r) = realPositive (Syn.subst σ J) (Syn.subst σ r) := by
  simp only [realPositive,ComplexLogarithmRemainder.re,subst_fstT,subst_rawGaussian,subst_rawDen,
    QuarticTaylorCoefficientProgram.subst_anchor,PTm.subst_add,PTm.subst_mul]

private theorem subst_realNegative {m : ℕ} (σ : Fin n → PTm m) (r : PTm n) :
    Syn.subst σ (realNegative r) = realNegative (Syn.subst σ r) := by
  simp only [realNegative,ComplexLogarithmRemainder.re,subst_fstT,subst_sndT,subst_rawGaussian]

/-- Crossed occurrences of this table stay off the physical right edge. -/
def rightAvoids (R J S X U : PTm n) : Fm PTm n :=
  let s := @Syn.shift PTm _ n
  let i : PTm (n+1) := var 0
  let r := entry (s R) i
  .all (lt i (length (s R)) ⟶ (crossingBit (s J) (s S) (s X) (s U) r ≐ one) ⟶
    neg (realPositive (s J) r ≐ two*rawDen r+realNegative r))

ipra_subst rightAvoids [subst_realPositive,subst_realNegative,subst_crossingBit,subst_entry,subst_length,
  subst_neg,Syn.subst_shift,Syn.shift_subst,one,two]

private theorem avoid_at (R J S X U i : PTm n) (h : Γ ⊢[PRAAx] rightAvoids R J S X U)
    (hi : Γ ⊢[PRAAx] lt i (length R)) (hit : Γ ⊢[PRAAx] crossingBit J S X U (entry R i) ≐ one) :
    Γ ⊢[PRAAx] neg (realPositive J (entry R i) ≐ two*rawDen (entry R i)+realNegative (entry R i)) := by
  have rule : Γ ⊢[PRAAx] lt i (length R) ⟶ (crossingBit J S X U (entry R i) ≐ one) ⟶
      neg (realPositive J (entry R i) ≐ two*rawDen (entry R i)+realNegative (entry R i)) := by
    simpa only [rightAvoids,Fm.subst_imp,Fm.subst_eq,subst_neg,subst_lt,subst_length,subst_crossingBit,
      subst_entry,subst_realPositive,subst_realNegative,subst_rawDen,PTm.subst_mul,PTm.subst_add,
      one,two,PTm.subst_succ,PTm.subst_zero,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE i
  exact (rule.impE hi).impE hit

private theorem right_ne_congr (J r r' : PTm n) (eq : Γ ⊢[PRAAx] r ≐ r')
    (h : Γ ⊢[PRAAx] neg (realPositive J r' ≐ two*rawDen r'+realNegative r')) :
    Γ ⊢[PRAAx] neg (realPositive J r ≐ two*rawDen r+realNegative r) := by
  have a : Γ ⊢[PRAAx] realPositive J r ≐ realPositive J r' := by
    ipra_congr (realPositive (var 0) (var 1) : PTm 2) with [.eqRefl J,eq] using [subst_realPositive]
  have d : Γ ⊢[PRAAx] rawDen r ≐ rawDen r' := by
    ipra_congr (rawDen (var 0) : PTm 1) with [eq] using [subst_rawDen]
  have v : Γ ⊢[PRAAx] realNegative r ≐ realNegative r' := by
    ipra_congr (realNegative (var 0) : PTm 1) with [eq] using [subst_realNegative]
  have b := congrAdd (congrMul (.eqRefl two) d) v
  exact .impI (h.wk.impE ((a.wk.eqSymm.eqTrans Prf.hyp0).eqTrans b.wk))

theorem append_right_avoids (R P J S X U : PTm n) (hR : Γ ⊢[PRAAx] rightAvoids R J S X U)
    (hP : Γ ⊢[PRAAx] neg (realPositive J P ≐ two*rawDen P+realNegative P)) :
    Γ ⊢[PRAAx] rightAvoids (appendPoint R P) J S X U := by
  refine .allI (.impI (.impI ?_))
  let s (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let r := entry (appendPoint (s R) (s P)) i
  let Δ := (crossingBit (s J) (s S) (s X) (s U) r ≐ one) :: lt i (length (appendPoint (s R) (s P))) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt i (length (appendPoint (s R) (s P))) := .hyp1
  have hit : Δ ⊢[PRAAx] crossingBit (s J) (s S) (s X) (s U) r ≐ one := .hyp0
  have rows : Δ ⊢[PRAAx] rightAvoids (s R) (s J) (s S) (s X) (s U) := by
    simpa only [s,Δ,Syn.shift,Fm.shift,subst_rightAvoids] using hR.shift.wk.wk
  have point : Δ ⊢[PRAAx] neg (realPositive (s J) (s P) ≐ two*rawDen (s P)+realNegative (s P)) := by
    simpa only [s,Δ,Syn.shift,Fm.shift,subst_neg,Fm.subst_eq,subst_realPositive,subst_realNegative,
      subst_rawDen,PTm.subst_mul,PTm.subst_add,two,one,PTm.subst_succ,PTm.subst_zero] using hP.shift.wk.wk
  have cases := append_point_cases (s R) (s P) i live
  have out : Δ ⊢[PRAAx] neg (realPositive (s J) r ≐ two*rawDen r+realNegative r) := by
    refine .orE cases ?_ (right_ne_congr (s J) r (s P) .hyp0 point.wk)
    let A := lt i (length (s R)) ⋏ (r ≐ entry (s R) i)
    have old : A :: Δ ⊢[PRAAx] A := Prf.hyp0
    have eq := old.andE₂
    have same : A :: Δ ⊢[PRAAx] crossingBit (s J) (s S) (s X) (s U) r ≐
        crossingBit (s J) (s S) (s X) (s U) (entry (s R) i) := by
      ipra_congr (crossingBit (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,eq] using [subst_crossingBit]
    exact right_ne_congr (s J) r (entry (s R) i) eq
      (avoid_at (s R) (s J) (s S) (s X) (s U) i rows.wk old.andE₁ (same.eqSymm.eqTrans hit.wk))
  simpa only [rightAvoids,Δ,s,i,r,Syn.shift,subst_appendPoint] using out

/-- Pay all crossed right gaps using the common denominator of the very
same extended packet. -/
theorem clearance_of_right_avoids (R J S X U T E : PTm n)
    (h : Γ ⊢[PRAAx] rightAvoids R J S X U) :
    Γ ⊢[PRAAx] crossedRightClearance R J S X U T (E+commonDenominator R) := by
  refine .allI (.impI (.impI ?_))
  let s (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let r := entry (s R) i
  let Δ := (crossingBit (s J) (s S) (s X) (s U) r ≐ one) :: lt i (length (s R)) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt i (length (s R)) := .hyp1
  have hit : Δ ⊢[PRAAx] crossingBit (s J) (s S) (s X) (s U) r ≐ one := .hyp0
  have rows : Δ ⊢[PRAAx] rightAvoids (s R) (s J) (s S) (s X) (s U) := by
    simpa only [s,Δ,Syn.shift,Fm.shift,subst_rightAvoids] using h.shift.wk.wk
  have paid := le_trans (root_denominator_le_common (s R) i live) (le_add_left (commonDenominator (s R)) (s E))
  have gap := right_clearance_of_ne (s J) (s T) (s E+commonDenominator (s R)) r paid
    (avoid_at (s R) (s J) (s S) (s X) (s U) i rows live hit)
  simpa only [crossedRightClearance,Δ,s,Syn.shift,i,r,PTm.subst_add,subst_commonDenominator] using gap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedContourAppendPoint
