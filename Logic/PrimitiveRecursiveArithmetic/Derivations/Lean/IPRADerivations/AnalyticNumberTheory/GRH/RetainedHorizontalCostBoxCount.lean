import IPRADerivations.AnalyticNumberTheory.GRH.RetainedHorizontalCostBoxes
import IPRADerivations.Foundations.AffineBandCount

/-! # Counting threshold boxes on the prescribed report grid -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalCostBoxCount

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open LeanProofs.IPRA.Foundations.BoundedSyntax
  (BFm bit bit_subst formula_subst bounded_reflection)
open LeanProofs.IPRA.Foundations.AffineBandCount (span scaled_count_le)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank)
open LeanProofs.IPRA.Foundations.BoundedReflection (sgB inst2_sgB)
open LeanProofs.IPRA.Signum (sg sg_succ)
open LeanProofs.IPRA.Common (congrSg)
open RetainedSelectedMeshSchedule (reportHeightDivisions safetyDenominator)
open RetainedHorizontalForbiddenHeight (signedGap subst_signedGap subst_reportHeightDivisions
  subst_safetyDenominator radiusSteps height_divisions_factor)
open RetainedHorizontalContourClearance (rootGapDenominator subst_rootGapDenominator)
open RetainedVerticalContourClearance (realGapNumerator subst_realGapNumerator)
open RetainedHorizontalPassingMark (quadratureCount valueRounding)
open RetainedHorizontalCostBoxes (poleAt pole_large_gaps height_gap_span real_gap_span)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def strictTest : BFm 2 := BFm.lt (var 0) (var 1)

private def strictBit (a b : PTm n) : PTm n := bit strictTest ![a,b]

ipra_subst strictBit [bit_subst]

private theorem strict_bit_reflect (a b : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (strictBit a b ≐ one) (lt a b) := by
  have h := bounded_reflection (Γ := Γ) strictTest ![a,b]
  rw [← formula_subst] at h
  simpa only [strictBit,strictTest,BFm.lt,BFm.le,BFm.subst,LeanProofs.IPRA.Foundations.BoundedSyntax.formula,
    PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,lt,le] using h

private theorem strict_of_bit_ne {a b : PTm n} (h : Γ ⊢[PRAAx] neg (strictBit a b ≐ zero)) :
    Γ ⊢[PRAAx] lt a b :=
  .orE (LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases strictTest ![a,b]) (.botE _ (.impE h.wk Prf.hyp0)) ((strict_bit_reflect a b).wk.iffMp Prf.hyp0)

ipra_subst valueRounding [subst_length, PTm.subst_succ]
ipra_subst quadratureCount [subst_valueRounding, subst_safetyDenominator]

/-- A strict inverse-threshold test on the raw original mark numerator. -/
def heightBit (J R r T b : PTm n) (top : Bool) : PTm n :=
  strictBit (T*signedGap J R b r top) (one*rootGapDenominator (reportHeightDivisions R) r)

/-- The corresponding strict test on the real quadrature numerator. -/
def realBit (J R r T i : PTm n) : PTm n :=
  let Q := quadratureCount R
  let S := num 4*Q
  strictBit (T*realGapNumerator J (Q+num 7*i) S r) (one*rootGapDenominator S r)

ipra_subst heightBit [subst_strictBit, subst_signedGap, subst_rootGapDenominator,
  subst_reportHeightDivisions, one]
ipra_subst realBit [subst_strictBit, subst_realGapNumerator, subst_rootGapDenominator,
  subst_quadratureCount, PTm.subst_num, one]

/-- Every large rounded pole sample satisfies the two exact coordinate tests. -/
theorem pole_large_bits (J R b i r T : PTm n) (top : Bool)
    (hT : Γ ⊢[PRAAx] le one T)
    (h : Γ ⊢[PRAAx] lt (valueRounding R*T) (poleAt J R b i r top)) :
    Γ ⊢[PRAAx] (heightBit J R r T b top ≐ one) ⋏ (realBit J R r T i ≐ one) :=
  let gaps := pole_large_gaps J R b i r T top hT h
  .andI ((strict_bit_reflect _ _).iffMpr gaps.andE₁) ((strict_bit_reflect _ _).iffMpr gaps.andE₂)

def boxData (J R r T : PTm n) : PTm n := pairT (pairT J R) (pairT r T)

ipra_subst boxData

def heightBody (top : Bool) : PTm 2 :=
  let p := fstT (var 1)
  let q := sndT (var 1)
  heightBit (fstT p) (sndT p) (fstT q) (sndT q) (var 0) top

def realBody : PTm 2 :=
  let p := fstT (var 1)
  let q := sndT (var 1)
  realBit (fstT p) (sndT p) (fstT q) (sndT q) (var 0)

theorem height_body_at (J R r T b : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (heightBody top) b (boxData J R r T) ≐ heightBit J R r T b top := by
  simp only [heightBody,inst2,subst_heightBit,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have p := fst_pair (Γ := Γ) (pairT J R) (pairT r T)
  have q := snd_pair (Γ := Γ) (pairT J R) (pairT r T)
  ipra_congr (heightBit (var 0) (var 1) (var 2) (var 3) (var 4) top : PTm 5)
    with [p.fstE,p.sndE,q.fstE,q.sndE,.eqRefl b] using [boxData,subst_heightBit]

theorem real_body_at (J R r T i : PTm n) :
    Γ ⊢[PRAAx] inst2 realBody i (boxData J R r T) ≐ realBit J R r T i := by
  simp only [realBody,inst2,subst_realBit,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have p := fst_pair (Γ := Γ) (pairT J R) (pairT r T)
  have q := snd_pair (Γ := Γ) (pairT J R) (pairT r T)
  ipra_congr (realBit (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [p.fstE,p.sndE,q.fstE,q.sndE,.eqRefl i] using [boxData,subst_realBit]

/-- Count the qualifying signed marks, including both original endpoints. -/
def heightCount (J R r T : PTm n) (top : Bool) : PTm n :=
  rank (heightBody top) (succ (reportHeightDivisions R)) (boxData J R r T)

/-- Count the qualifying real nodes of the original left-endpoint quadrature. -/
def realCount (J R r T : PTm n) : PTm n :=
  rank realBody (quadratureCount R) (boxData J R r T)

theorem height_count_bound (J R r T : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] le (T*heightCount J R r T top) (two*reportHeightDivisions R+T) := by
  refine scaled_count_le (.allI (.allI (.impI (.impI ?_))))
  let s (a : PTm n) := Syn.shift (Syn.shift a)
  let d := boxData (s J) (s R) (s r) (s T)
  let N := succ (reportHeightDivisions (s R))
  let kept (i : PTm (n+2)) := lt i N ⋏ neg (inst2 (heightBody top) i d ≐ zero)
  let Δ := kept (var 0) :: kept (var 1) :: (Γ.map Fm.shift).map Fm.shift
  have close (b : PTm (n+2)) (h : Δ ⊢[PRAAx] kept b) :
      Δ ⊢[PRAAx] lt (s T*signedGap (s J) (s R) b (s r) top)
        (one*rootGapDenominator (reportHeightDivisions (s R)) (s r)) :=
    strict_of_bit_ne (Order.ne_zero_congr (height_body_at (s J) (s R) (s r) (s T) b top) h.andE₂)
  have result := height_gap_span (s J) (s R) (var 1) (var 0) (s r) (s T) top
    (close (var 1) Prf.hyp1) (close (var 0) Prf.hyp0)
  simpa only [span,s,Δ,kept,N,d,Syn.shift,subst_boxData,subst_reportHeightDivisions,
    PTm.subst_succ,PTm.subst_mul,two,one,PTm.subst_zero] using result

theorem real_count_bound (J R r T : PTm n) :
    Γ ⊢[PRAAx] le ((num 7*T)*realCount J R r T) (two*(num 4*quadratureCount R)+num 7*T) := by
  refine scaled_count_le (.allI (.allI (.impI (.impI ?_))))
  let s (a : PTm n) := Syn.shift (Syn.shift a)
  let d := boxData (s J) (s R) (s r) (s T)
  let Q := quadratureCount (s R)
  let S := num 4*Q
  let kept (i : PTm (n+2)) := lt i Q ⋏ neg (inst2 realBody i d ≐ zero)
  let Δ := kept (var 0) :: kept (var 1) :: (Γ.map Fm.shift).map Fm.shift
  have close (i : PTm (n+2)) (h : Δ ⊢[PRAAx] kept i) :
      Δ ⊢[PRAAx] lt (s T*realGapNumerator (s J) (Q+num 7*i) S (s r))
        (one*rootGapDenominator S (s r)) :=
    strict_of_bit_ne (Order.ne_zero_congr (real_body_at (s J) (s R) (s r) (s T) i) h.andE₂)
  have result := real_gap_span (s J) (s R) (var 1) (var 0) (s r) (s T)
    (close (var 1) Prf.hyp1) (close (var 0) Prf.hyp0)
  have bounds : Δ ⊢[PRAAx] lt ((num 7*s T)*var 0) ((num 7*s T)*var 1+two*S) :=
    lt_congr (by ipra_ring) (by dsimp only [S,Q]; ipra_ring) result
  simpa only [span,s,Δ,kept,Q,S,d,Syn.shift,subst_boxData,subst_quadratureCount,
    PTm.subst_mul,PTm.subst_num,two,one,PTm.subst_succ,PTm.subst_zero] using bounds


ipra_subst poleAt [subst_valueRounding, subst_safetyDenominator, subst_quadratureCount,
  RetainedHorizontalCostSample.subst_roundedNumerator, RetainedHorizontalCostSample.subst_reportPoint,
  LeanProofs.IPRA.Analysis.GaussianRationalMetric.subst_qsub]

/-- The exact test that the report's rounded numerator exceeds the threshold. -/
def largeBit (J R b i r T : PTm n) (top : Bool) : PTm n :=
  strictBit (valueRounding R*T) (poleAt J R b i r top)

ipra_subst largeBit [subst_strictBit, subst_valueRounding, subst_poleAt]

theorem large_bit_one_iff (J R b i r T : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] Fm.iff (largeBit J R b i r T top ≐ one) (lt (valueRounding R*T) (poleAt J R b i r top)) :=
  strict_bit_reflect _ _

def largeMatrix (top : Bool) : PTm 3 :=
  let p := fstT (var 2)
  let q := sndT (var 2)
  largeBit (fstT p) (sndT p) (var 0) (var 1) (fstT q) (sndT q) top

theorem large_matrix_at (J R b i r T : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst3 (largeMatrix top) b i (boxData J R r T) ≐ largeBit J R b i r T top := by
  simp only [largeMatrix,inst3,subst_largeBit,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  have p := fst_pair (Γ := Γ) (pairT J R) (pairT r T)
  have q := snd_pair (Γ := Γ) (pairT J R) (pairT r T)
  ipra_congr (largeBit (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) top : PTm 6)
    with [p.fstE,p.sndE,.eqRefl b,.eqRefl i,q.fstE,q.sndE] using [boxData,subst_largeBit]

private def rectangle (top : Bool) : PTm 3 :=
  inst2 (sgB (heightBody top)) (var 0) (var 2) * inst2 (sgB realBody) (var 1) (var 2)

private theorem rectangle_at (b i x : PTm n) (top : Bool) :
    inst3 (rectangle top) b i x =
      inst2 (sgB (heightBody top)) b x * inst2 (sgB realBody) i x := by
  simp only [rectangle, inst3, PTm.subst_mul, subst_inst2, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private theorem large_bit_le_box (J R b i r T : PTm n) (top : Bool) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] le (largeBit J R b i r T top) (sg (heightBit J R r T b top)*sg (realBit J R r T i)) := by
  let A := largeBit J R b i r T top
  let H := heightBit J R r T b top
  let X := realBit J R r T i
  refine .orE (LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases strictTest ![valueRounding R*T,poleAt J R b i r top]) ?_ ?_
  · exact le_congr Prf.hyp0.eqSymm (.eqRefl _) (zero_le _)
  · let Δ := (A ≐ one) :: Γ
    have high := (large_bit_one_iff (Γ := Γ) J R b i r T top).wk.iffMp Prf.hyp0
    have inside := pole_large_bits (Γ := Δ) J R b i r T top hT.wk high
    have box : Δ ⊢[PRAAx] sg H*sg X ≐ one :=
      (congrMul ((congrSg inside.andE₁).eqTrans (sg_succ zero))
        ((congrSg inside.andE₂).eqTrans (sg_succ zero))).eqTrans (one_mul one)
    exact le_congr Prf.hyp0.eqSymm box.eqSymm (le_refl one)

private theorem large_le_rectangle (J R b i r T : PTm n) (top : Bool) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] le (inst3 (largeMatrix top) b i (boxData J R r T))
      (inst3 (rectangle top) b i (boxData J R r T)) := by
  rw [rectangle_at, inst2_sgB, inst2_sgB]
  exact le_congr (large_matrix_at J R b i r T top).eqSymm
    (congrMul (congrSg (height_body_at J R r T b top)) (congrSg (real_body_at J R r T i))).eqSymm
    (large_bit_le_box J R b i r T top hT)

private theorem large_row_le_rectangle (J R b r T : PTm n) (top : Bool) (hT : Γ ⊢[PRAAx] le one T) :
    let x := boxData J R r T
    let Q := quadratureCount R
    Γ ⊢[PRAAx] le (ap2 (sumF (rowB (largeMatrix top))) Q (pairT b x))
      (ap2 (sumF (rowB (rectangle top))) Q (pairT b x)) := by
  intro x Q
  refine sum_le_params _ _ _ _ _ (.allI (.impI ?_))
  let s (a : PTm n) := Syn.shift a
  let d := boxData (s J) (s R) (s r) (s T)
  let Δ := lt (var 0) (s Q) :: Γ.map Fm.shift
  rw [show Syn.shift (pairT b x) = pairT (s b) d by simp only [s,d,x,Syn.shift,subst_pairT,subst_boxData],
    inst2_rowB, inst2_rowB]
  have pos : Δ ⊢[PRAAx] le one (s T) := by
    simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,one,PTm.subst_succ,PTm.subst_zero] using hT.shift.wk
  have read (g : PTm 3) := congrInst3 (Γ := Δ) g (fst_pair (s b) d) (.eqRefl (var 0)) (snd_pair (s b) d)
  exact le_congr (read (largeMatrix top)).eqSymm (read (rectangle top)).eqSymm
    (large_le_rectangle (s J) (s R) (s b) (var 0) (s r) (s T) top pos)

private theorem rectangle_row (b Q x : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] ap2 (sumF (rowB (rectangle top))) Q (pairT b x) ≐
      inst2 (sgB (heightBody top)) b x * rank realBody Q x := by
  refine sum_scale_bounded _ _ Q _ x (pairT b x) (.allI (.impI ?_))
  rw [show Syn.shift (pairT b x) = pairT (Syn.shift b) (Syn.shift x) by simp only [Syn.shift,subst_pairT],
    inst2_rowB]
  have shiftScale : Syn.shift (inst2 (sgB (heightBody top)) b x) =
      inst2 (sgB (heightBody top)) (Syn.shift b) (Syn.shift x) := by
    simp only [Syn.shift,subst_inst2]
  rw [shiftScale, ← rectangle_at]
  exact congrInst3 _ (fst_pair _ _) (.eqRefl _) (snd_pair _ _)

private theorem rectangle_total (N Q x : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] ap2 (sumF (oB (rectangle top))) N (pairT Q x) ≐
      rank realBody Q x * rank (heightBody top) N x := by
  refine sum_scale_bounded _ _ N _ x (pairT Q x) (.allI (.impI ?_))
  rw [show Syn.shift (pairT Q x) = pairT (Syn.shift Q) (Syn.shift x) by simp only [Syn.shift,subst_pairT]]
  have scale : Syn.shift (rank realBody Q x) = rank realBody (Syn.shift Q) (Syn.shift x) := by
    simp only [Syn.shift,rank,subst_ap2]
  rw [scale]
  exact (oB_at _ _ _ _).eqTrans ((rectangle_row _ _ _ _).eqTrans (mul_comm _ _))

/-- The number of exact rounded samples above the threshold for one root and sign. -/
def largeCount (J R r T : PTm n) (top : Bool) : PTm n :=
  ap2 (sumF (oB (largeMatrix top))) (succ (reportHeightDivisions R))
    (pairT (quadratureCount R) (boxData J R r T))

/-- High samples are bounded by the product of the two native coordinate counts. -/
theorem large_count_le_box (J R r T : PTm n) (top : Bool) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] le (largeCount J R r T top) (realCount J R r T * heightCount J R r T top) := by
  let N := succ (reportHeightDivisions R)
  let Q := quadratureCount R
  let x := boxData J R r T
  let z := pairT Q x
  have h : Γ ⊢[PRAAx] le (largeCount J R r T top) (ap2 (sumF (oB (rectangle top))) N z) := by
    refine sum_le_params _ _ _ _ _ (.allI (.impI ?_))
    let s (a : PTm n) := Syn.shift a
    let d := boxData (s J) (s R) (s r) (s T)
    let Δ := lt (var 0) (s N) :: Γ.map Fm.shift
    rw [show Syn.shift z = pairT (quadratureCount (s R)) d by
      simp only [s,z,Q,d,x,Syn.shift,subst_pairT,subst_quadratureCount,subst_boxData]]
    have pos : Δ ⊢[PRAAx] le one (s T) := by
      simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,one,PTm.subst_succ,PTm.subst_zero] using hT.shift.wk
    exact le_congr (oB_at _ _ _ _).eqSymm (oB_at _ _ _ _).eqSymm
      (large_row_le_rectangle (s J) (s R) (var 0) (s r) (s T) top pos)
  exact le_congr (.eqRefl _) (rectangle_total N Q x top) h

/-- The scaled rectangular count for the exact high rounded numerators. -/
theorem large_count_scaled (J R r T : PTm n) (top : Bool) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] le ((num 7*T)*T*largeCount J R r T top)
      ((two*(num 4*quadratureCount R)+num 7*T)*(two*reportHeightDivisions R+T)) := by
  let H := heightCount J R r T top
  let W := two*(num 4*quadratureCount R)+num 7*T
  have raw := mul_le_mul_left (num 7*T*T) (large_count_le_box J R r T top hT)
  have side := le_trans (mul_le_mul_right (T*H) (real_count_bound (Γ := Γ) J R r T))
    (mul_le_mul_left W (height_count_bound J R r T top))
  exact le_trans raw (le_congr (by ipra_ring) (.eqRefl _) side)


theorem quadrature_eq_height_divisions (R : PTm n) :
    Γ ⊢[PRAAx] quadratureCount R ≐ reportHeightDivisions R := by
  refine .eqTrans ?_ (height_divisions_factor R).eqSymm
  simp only [quadratureCount,valueRounding,safetyDenominator,radiusSteps]
  ipra_ring

/-- For thresholds up to a mesh length, the count has an inverse-square bound
with a single integer constant suitable for summing threshold levels. -/
theorem large_count_inverse_square (J R r T : PTm n) (top : Bool)
    (hT : Γ ⊢[PRAAx] le one T) (hTM : Γ ⊢[PRAAx] le T (reportHeightDivisions R)) :
    Γ ⊢[PRAAx] le (T*T*largeCount J R r T top) (num 9*(reportHeightDivisions R*quadratureCount R)) := by
  let M := reportHeightDivisions R
  let Q := quadratureCount R
  let H := heightCount J R r T top
  let X := realCount J R r T
  have hTQ : Γ ⊢[PRAAx] le T Q :=
    le_congr (.eqRefl _) (quadrature_eq_height_divisions R).eqSymm hTM
  have heights : Γ ⊢[PRAAx] le (T*H) (num 3*M) :=
    le_trans (height_count_bound J R r T top)
      (le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left (two*M) hTM))
  have realUpper : Γ ⊢[PRAAx] le (two*(num 4*Q)+num 7*T) (num 7*(num 3*Q)) := by
    have monotone := add_le_add_left (two*(num 4*Q)) (mul_le_mul_left (num 7) hTQ)
    exact le_trans monotone (le_congr (by ipra_ring) (by ipra_ring) (le_add_right (num 15*Q) (num 6*Q)))
  have realScaled : Γ ⊢[PRAAx] le (num 7*(T*X)) (num 7*(num 3*Q)) :=
    le_congr (by ipra_ring) (.eqRefl _) (le_trans (real_count_bound J R r T) realUpper)
  have nodes : Γ ⊢[PRAAx] le (T*X) (num 3*Q) := by
    refine .orE (lt_or_le (num 3*Q) (T*X)) ?_ Prf.hyp0
    exact le_lt_absurd _ realScaled.wk (Order.mul_lt_mul_left (Common.one_le_succ (num 6)) Prf.hyp0)
  have counted := mul_le_mul_left (T*T) (large_count_le_box J R r T top hT)
  have area := le_trans (mul_le_mul_right (T*H) nodes) (mul_le_mul_left (num 3*Q) heights)
  exact le_trans counted (le_congr (by ipra_ring) (by ipra_ring) area)

/-- A threshold at or above the original pole cap gives an empty high test. -/
theorem large_bit_zero_of_cap (J R b i r T : PTm n) (top : Bool)
    (hGT : Γ ⊢[PRAAx] le (safetyDenominator R) T) :
    Γ ⊢[PRAAx] largeBit J R b i r T top ≐ zero := by
  refine .orE (LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases strictTest
    ![valueRounding R*T,poleAt J R b i r top]) Prf.hyp0 ?_
  have high := (large_bit_one_iff (Γ := Γ) J R b i r T top).wk.iffMp Prf.hyp0
  have cap : Γ ⊢[PRAAx] le (poleAt J R b i r top) (valueRounding R*safetyDenominator R) :=
    (RetainedHorizontalCostSample.rounded_numerator_spec _ _ _).andE₂
  exact le_lt_absurd _ (le_trans cap.wk (mul_le_mul_left (valueRounding R) hGT.wk)) high


/-- No original sample exceeds a threshold at or above the pole cap. -/
theorem large_count_zero_of_cap (J R r T : PTm n) (top : Bool)
    (hGT : Γ ⊢[PRAAx] le (safetyDenominator R) T) :
    Γ ⊢[PRAAx] largeCount J R r T top ≐ zero := by
  have row {k : ℕ} {Δ : List (Fm PTm k)} (j V b z U : PTm k)
      (cap : Δ ⊢[PRAAx] le (safetyDenominator V) U) :
      Δ ⊢[PRAAx] ap2 (sumF (rowB (largeMatrix top))) (quadratureCount V)
        (pairT b (boxData j V z U)) ≐ zero := by
    let s (a : PTm k) := Syn.shift a
    let x := boxData (s j) (s V) (s z) (s U)
    refine sum_zero_of_all _ _ (.allI ?_) _
    rw [show Syn.shift (pairT b (boxData j V z U)) = pairT (s b) x by
      simp only [s,x,Syn.shift,subst_pairT,subst_boxData], inst2_rowB]
    have h : Δ.map Fm.shift ⊢[PRAAx] le (safetyDenominator (s V)) (s U) := by
      simpa only [s,Fm.shift,Syn.shift,subst_le,subst_safetyDenominator] using cap.shift
    exact (congrInst3 _ (fst_pair (s b) x) (.eqRefl _) (snd_pair (s b) x)).eqTrans
      ((large_matrix_at (s j) (s V) (s b) (var 0) (s z) (s U) top).eqTrans
        (large_bit_zero_of_cap (s j) (s V) (s b) (var 0) (s z) (s U) top h))
  unfold largeCount
  refine sum_zero_of_all _ _ (.allI ?_) _
  let s (a : PTm n) := Syn.shift a
  rw [show Syn.shift (pairT (quadratureCount R) (boxData J R r T)) =
      pairT (quadratureCount (s R)) (boxData (s J) (s R) (s r) (s T)) by
    simp only [s,Syn.shift,subst_pairT,subst_quadratureCount,subst_boxData]]
  have cap : Γ.map Fm.shift ⊢[PRAAx] le (safetyDenominator (s R)) (s T) := by
    simpa only [s,Fm.shift,Syn.shift,subst_le,subst_safetyDenominator] using hGT.shift
  exact (oB_at _ _ _ _).eqTrans (row (s J) (s R) (var 0) (s r) (s T) cap)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalCostBoxCount
