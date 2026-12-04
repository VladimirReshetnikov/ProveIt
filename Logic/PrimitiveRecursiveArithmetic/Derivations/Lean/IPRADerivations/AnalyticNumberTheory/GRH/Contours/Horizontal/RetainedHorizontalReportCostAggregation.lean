import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalReportCellTransport
import IPRADerivations.Core.BlockSum
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalCostFold

/-! Aggregate the literal horizontal cost over the report's real-coordinate blocks. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalReportCostAggregation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.BlockSum (flatB flat_at flatten)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def repeatCell (f : PTm 2) : PTm 3 := inst2 f (var 0) (var 2)

private theorem repeat_cell_at (f : PTm 2) (i j x : PTm n) :
    inst3 (repeatCell f) i j x = inst2 f i x := by
  simp only [repeatCell,subst_inst2,inst3,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

private theorem repeat_row_at (f : PTm 2) (i j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowB (repeatCell f)) j (pairT i x) ≐ inst2 f i x := by
  rw [inst2_rowB,repeat_cell_at]
  exact congrInst2 f (fst_pair _ _) (snd_pair _ _)

private theorem repeat_block_at (f : PTm 2) (D i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (oB (repeatCell f)) i (pairT D x) ≐ D*inst2 f i x := by
  refine (oB_at (repeatCell f) i D x).eqTrans ?_
  refine (sum_congr_bounded _ (var 1) (pairT i x) (inst2 f i x) D
    (.allI (.impI ?_))).eqTrans (sum_const_param D _)
  let sh (u : PTm n) := Syn.shift u
  let Δ := lt (var 0) (sh D) :: Γ.map Fm.shift
  rw [show inst2 (var 1) (var 0) (sh (inst2 f i x)) = sh (inst2 f i x) by simp [inst2]]
  simpa only [sh,Δ,Syn.shift,subst_pairT,subst_inst2] using
    (repeat_row_at (Γ := Δ) f (sh i) (var 0) (sh x))

private theorem sum_repeat (f : PTm 2) (Q D x : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] ap2 (sumF (flatB (repeatCell f))) (Q*D) (pairT D x) ≐
      D*ap2 (sumF f) Q x := by
  refine (flatten (repeatCell f) (Common.pos_of_one_le hD)).eqTrans
    (sum_scale_bounded (oB (repeatCell f)) f Q D x (pairT D x) (.allI (.impI ?_)))
  let sh (u : PTm n) := Syn.shift u
  let Δ := lt (var 0) (sh Q) :: Γ.map Fm.shift
  simpa only [sh,Δ,Syn.shift,subst_pairT] using (repeat_block_at (Γ := Δ) f (sh D) (var 0) (sh x))

private def repeatOffsetBody (f : PTm 2) : PTm 2 := offB (flatB (repeatCell f))

private def repeatOffsetData (D A x : PTm n) : PTm n := pairT A (pairT D x)

ipra_subst repeatOffsetData

private theorem repeat_offset_at (f : PTm 2) (D A x j : PTm n) :
    Γ ⊢[PRAAx] inst2 (repeatOffsetBody f) j (repeatOffsetData D A x) ≐ inst2 f (quo (A+j) D) x := by
  unfold repeatOffsetBody repeatOffsetData
  refine (inst2_offB_pair (flatB (repeatCell f)) j A (pairT D x)).eqTrans ?_
  simpa only [repeat_cell_at] using flat_at (Γ := Γ) (repeatCell f) (A+j) D x

private theorem sum_repeat_offset_le (f : PTm 2) (Q D A M x : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hM : Γ ⊢[PRAAx] le (A+M) (Q*D)) :
    Γ ⊢[PRAAx] le (ap2 (sumF (repeatOffsetBody f)) M (repeatOffsetData D A x))
      (D*ap2 (sumF f) Q x) := by
  let g := flatB (repeatCell f)
  let y := pairT D x
  have r : Γ ⊢[PRAAx] le (ap2 (sumF (repeatOffsetBody f)) M (repeatOffsetData D A x))
      (ap2 (sumF g) (A+M) y) :=
    le_congr (.eqRefl _) (sum_split g A M y).eqSymm (le_add_left _ _)
  have s : Γ ⊢[PRAAx] le (ap2 (sumF g) (A+M) y) (ap2 (sumF g) (Q*D) y) := by
    apply le_of_eq_add
    exact (congrAp2 (sumF g) (eq_add_of_le hM) (.eqRefl _)).eqTrans (sum_split g (A+M) _ y)
  exact le_congr (.eqRefl _) (sum_repeat f Q D x hD) (le_trans r s)


open RetainedHorizontalCostFold (rowTotal row_body_at diskCount count_body_at subst_rowData subst_diskData)
open RetainedHorizontalCostDiskMask (diskBit)
open RetainedHorizontalPassingMark (quadratureCount valueRounding)
open RetainedHorizontalCostSample (reportPoint subst_reportPoint subst_reportHeightDivisions subst_safetyDenominator)
open RetainedSelectedMeshSchedule (reportHeightDivisions)
open RetainedHorizontalReportCellTransport (coarseIndex subst_coarseIndex marked_actual_pole_cost_le_report)
open RetainedHorizontalContourGeometry (rowCount subst_rowCount)
open RetainedHorizontalContourFold (queryRows subst_queryRows)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedHorizontalMarkSearch (findMark subst_findMark)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)

ipra_subst meshDenominator [PTm.subst_num]
ipra_subst leftNumerator [two,PTm.subst_succ,PTm.subst_zero]
ipra_subst heightNumerator [PTm.subst_num]
ipra_subst valueRounding [PTm.subst_succ]
ipra_subst quadratureCount [subst_valueRounding,subst_safetyDenominator]

private theorem subst_query_ready {d : ℕ} (σ : Fin n → PTm d) (T U : PTm n) (top : Bool) :
    Syn.subst σ (if top then T else U) = (if top then Syn.subst σ T else Syn.subst σ U) := by
  cases top <;> rfl

/-- Sum the same-node rounded cost transport over the exact disk mask.
The surcharge counts only the selected original occurrences. -/
theorem marked_row_cost_le_report (q J R N a m atop abot A j : PTm n) (top : Bool)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (hL : let M := reportHeightDivisions R
      Γ ⊢[PRAAx] le (A*leftNumerator N M a) (two*(A*meshDenominator N M)))
    (hj : let M := reportHeightDivisions R
      Γ ⊢[PRAAx] lt j (rowCount (A*meshDenominator N M) (A*leftNumerator N M a)))
    (hb : Γ ⊢[PRAAx] le (findMark q J R atop abot) (reportHeightDivisions R)) :
    let b := findMark q J R atop abot
    let M := reportHeightDivisions R
    let S := A*meshDenominator N M
    let L := A*leftNumerator N M a
    let U := A*heightNumerator J N M b
    let V := queryRows J S L (if top then U else zero) (if top then zero else U)
    let i := coarseIndex N M a A j
    let W := valueRounding R
    Γ ⊢[PRAAx] le (rowTotal J R m W (entry V j) top)
      (rowTotal J R m W (reportPoint J R b (quadratureCount R) i top) top+two*diskCount J R m top) := by
  let b := findMark q J R atop abot
  let M := reportHeightDivisions R
  let S := A*meshDenominator N M
  let L := A*leftNumerator N M a
  let U := A*heightNumerator J N M b
  let V := queryRows J S L (if top then U else zero) (if top then zero else U)
  let i := coarseIndex N M a A j
  let W := valueRounding R
  let z := entry V j
  let v := reportPoint J R b (quadratureCount R) i top
  change Γ ⊢[PRAAx] le (rowTotal J R m W z top) (rowTotal J R m W v top+two*diskCount J R m top)
  unfold rowTotal diskCount
  refine le_congr (one_mul _) (congrAdd (one_mul _) (.eqRefl _))
    (sum_scaled_le_weighted_pair _ _ _ one one two _ _ _ _ (.allI (.impI ?_)))
  let sh (u : PTm n) := Syn.shift u
  let k : PTm (n+1) := var 0
  let Δ := lt k (sh (length R)) :: Γ.map Fm.shift
  have hk : Δ ⊢[PRAAx] lt k (length (sh R)) := by
    have h0 : Δ ⊢[PRAAx] lt k (sh (length R)) := Prf.hyp0
    simpa only [sh,Syn.shift,subst_length] using h0
  have atRow : Δ ⊢[PRAAx] le
      (RetainedHorizontalCostSample.roundedNumerator (sh W)
        (RetainedSelectedMeshSchedule.safetyDenominator (sh R)) (GaussianRationalMetric.qsub (sh z) (entry (sh R) k)))
      (RetainedHorizontalCostSample.roundedNumerator (sh W)
        (RetainedSelectedMeshSchedule.safetyDenominator (sh R)) (GaussianRationalMetric.qsub (sh v) (entry (sh R) k))+two) := by
    -- The already checked cell transport applies with the fresh root index.
    have l' : Δ ⊢[PRAAx] le (sh A*leftNumerator (sh N) (reportHeightDivisions (sh R)) (sh a))
        (two*(sh A*meshDenominator (sh N) (reportHeightDivisions (sh R)))) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,
        subst_leftNumerator,subst_meshDenominator,subst_reportHeightDivisions] using hL.shift.wk
    have j' : Δ ⊢[PRAAx] lt (sh j)
        (rowCount (sh A*meshDenominator (sh N) (reportHeightDivisions (sh R)))
          (sh A*leftNumerator (sh N) (reportHeightDivisions (sh R)) (sh a))) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_lt,PTm.subst_mul,subst_rowCount,
        subst_leftNumerator,subst_meshDenominator,subst_reportHeightDivisions] using hj.shift.wk
    have b' : Δ ⊢[PRAAx] le (findMark (sh q) (sh J) (sh R) (sh atop) (sh abot))
        (reportHeightDivisions (sh R)) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_findMark,subst_reportHeightDivisions] using hb.shift.wk
    have point := (marked_actual_pole_cost_le_report (sh q) (sh J) (sh R) (sh N) (sh a)
      (sh atop) (sh abot) (sh A) (sh j) k top (Order.shift_one_le hA).wk
        (Order.shift_one_le hN).wk l' j' hk b').andE₂
    simpa only [Δ,W,z,v,V,S,L,U,M,b,i,sh,subst_valueRounding,subst_entry,subst_reportPoint,
      subst_quadratureCount,subst_coarseIndex,subst_queryRows,subst_query_ready,Syn.shift,
      PTm.subst_mul,PTm.subst_zero,subst_meshDenominator,subst_leftNumerator,subst_heightNumerator,
      subst_reportHeightDivisions,subst_findMark] using point
  let bit := diskBit (sh J) (sh R) (sh m) (entry (sh R) k) top
  have left := row_body_at (Γ := Δ) (sh J) (sh R) (sh m) (sh W) (sh z) k top
  have right := row_body_at (Γ := Δ) (sh J) (sh R) (sh m) (sh W) (sh v) k top
  have mask := count_body_at (Γ := Δ) (sh J) (sh R) (sh m) k top
  have u := le_congr ((congrMul (.eqRefl one) left).eqTrans (one_mul _)).eqSymm
      ((congrAdd ((congrMul (.eqRefl one) right).eqTrans (one_mul _))
        (congrMul (.eqRefl two) mask)).eqSymm)
      (le_congr (.eqRefl _) (by dsimp only [bit]; ipra_ring) (mul_le_mul_left bit atRow))
  simpa only [sh,k,Δ,Syn.shift,subst_rowData,subst_diskData,PTm.subst_zero,PTm.subst_succ,one,two] using u


open RetainedHorizontalCostFold (diskData sideTotal side_body_at subst_sideData subst_diskCount
  subst_rowTotal)

private def actualCostBody (top : Bool) : PTm 2 :=
  let p := fstT (fstT (var 1))
  rowTotal (fstT p) (sndT p) (sndT (fstT (var 1))) (valueRounding (sndT p))
    (entry (sndT (var 1)) (var 0)) top

private def reportCostBody (top : Bool) : PTm 2 :=
  let p := fstT (fstT (var 1))
  let J := fstT p
  let R := sndT p
  rowTotal J R (sndT (fstT (var 1))) (valueRounding R)
    (reportPoint J R (sndT (var 1)) (quadratureCount R) (var 0) top) top

private theorem actual_cost_at (J R a V i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (actualCostBody top) i (pairT (diskData J R a) V) ≐
      rowTotal J R a (valueRounding R) (entry V i) top := by
  simp only [inst2,actualCostBody,subst_rowTotal,subst_valueRounding,subst_fstT,subst_sndT,
    subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have h := fst_pair (Γ := Γ) (diskData J R a) V
  ipra_congr (rowTotal (var 0) (var 1) (var 2) (valueRounding (var 1))
    (entry (var 3) (var 4)) top : PTm 5)
    with [h.fstE.fstE,h.fstE.sndE,h.sndE,snd_pair _ _,.eqRefl i] using [diskData,subst_valueRounding]

private theorem report_cost_at (J R a b i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (reportCostBody top) i (pairT (diskData J R a) b) ≐
      rowTotal J R a (valueRounding R) (reportPoint J R b (quadratureCount R) i top) top := by
  simp only [inst2,reportCostBody,subst_rowTotal,subst_valueRounding,subst_quadratureCount,
    subst_reportPoint,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have h := fst_pair (Γ := Γ) (diskData J R a) b
  ipra_congr (rowTotal (var 0) (var 1) (var 2) (valueRounding (var 1))
    (reportPoint (var 0) (var 1) (var 3) (quadratureCount (var 1)) (var 4) top) top : PTm 5)
    with [h.fstE.fstE,h.fstE.sndE,h.sndE,snd_pair _ _,.eqRefl i]
    using [diskData,subst_valueRounding,subst_quadratureCount]

/-- The rounded disk-mask cost summed in actual horizontal query order. -/
def actualRowsCost (J R a V M : PTm n) (top : Bool) : PTm n :=
  ap2 (sumF (actualCostBody top)) M (pairT (diskData J R a) V)

private theorem report_cost_sum (J R a b : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] ap2 (sumF (reportCostBody top)) (quadratureCount R) (pairT (diskData J R a) b) ≐
      sideTotal J R a b (quadratureCount R) (valueRounding R) top := by
  unfold sideTotal
  refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let sh (t : PTm n) := Syn.shift t
  let Δ := lt (var 0) (sh (quadratureCount R)) :: Γ.map Fm.shift
  simpa only [sh,Δ,Syn.shift,subst_pairT,subst_diskData,subst_sideData,
    subst_quadratureCount,subst_valueRounding] using
    (report_cost_at (Γ := Δ) (sh J) (sh R) (sh a) (sh b) (var 0) top).eqTrans
      (side_body_at (sh J) (sh R) (sh a) (sh b) (quadratureCount (sh R))
        (valueRounding (sh R)) (var 0) top).eqSymm

/-- Sum the marked disk cost over the literal fine mesh. The auxiliary
report cost is charged once per full-width block, so truncation at the
selected left abscissa can only lower the bound. -/
theorem marked_rows_cost_le_report (q J R N a m atop abot A : PTm n) (top : Bool)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (hL : let M := reportHeightDivisions R
      Γ ⊢[PRAAx] le (A*leftNumerator N M a) (two*(A*meshDenominator N M)))
    (hb : Γ ⊢[PRAAx] le (findMark q J R atop abot) (reportHeightDivisions R)) :
    let b := findMark q J R atop abot
    let M := reportHeightDivisions R
    let S := A*meshDenominator N M
    let L := A*leftNumerator N M a
    let U := A*heightNumerator J N M b
    let V := queryRows J S L (if top then U else zero) (if top then zero else U)
    let Q := quadratureCount R
    Γ ⊢[PRAAx] le (actualRowsCost J R m V (rowCount S L) top)
      ((num 7*(A*two*N))*(sideTotal J R m b Q (valueRounding R) top+Q*(two*diskCount J R m top))) := by
  let b := findMark q J R atop abot
  let M := reportHeightDivisions R
  let S := A*meshDenominator N M
  let L := A*leftNumerator N M a
  let U := A*heightNumerator J N M b
  let V := queryRows J S L (if top then U else zero) (if top then zero else U)
  let Q := quadratureCount R
  let T := rowCount S L
  let F := A*two*N
  let D := num 7*F
  let C := A*a*M
  let t := (var 1 : PTm 2)
  let f := PairedSum.mixB (reportCostBody top) t
  let E := two*diskCount J R m top
  let y := pairT (pairT (diskData J R m) b) E
  have hF : Γ ⊢[PRAAx] le one F := GaussianRationalHorner.positive_product _ _
    (GaussianRationalHorner.positive_product _ _ hA (le_succ_self one)) hN
  have hD : Γ ⊢[PRAAx] le one D :=
    GaussianRationalHorner.positive_product _ _ (Common.one_le_succ (num 6)) hF
  have len : Γ ⊢[PRAAx] le (C+T) (Q*D) := by
    apply le_of_add_le_add_right (c := F*M)
    have start : Γ ⊢[PRAAx] (C+T)+F*M ≐ L+T := by unfold C F L leftNumerator; ipra_ring
    have end' : Γ ⊢[PRAAx] two*S ≐ (Q*D)+F*M :=
      (by simp only [S,F,D,meshDenominator]; ipra_ring : Γ ⊢[PRAAx] two*S ≐ (M*D)+F*M).eqTrans
        (congrAdd (congrMul (RetainedHorizontalCostGridBounds.quadrature_count_eq_height_divisions R).eqSymm
          (.eqRefl _)) (.eqRefl _))
    exact le_congr start.eqSymm end' (
      le_congr (.eqRefl _) (eq_add_of_le hL).eqSymm (le_refl (L+T)))
  have step : Γ ⊢[PRAAx] le (actualRowsCost J R m V T top)
      (ap2 (sumF (repeatOffsetBody f)) T (repeatOffsetData D C y)) := by
    unfold actualRowsCost
    refine sum_le_params _ _ _ _ _ (.allI (.impI ?_))
    let sh (u : PTm n) := Syn.shift u
    let j : PTm (n+1) := var 0
    let Δ := lt j (sh T) :: Γ.map Fm.shift
    let I := coarseIndex (sh N) (reportHeightDivisions (sh R)) (sh a) (sh A) j
    have l' : Δ ⊢[PRAAx] le (sh A*leftNumerator (sh N) (reportHeightDivisions (sh R)) (sh a))
        (two*(sh A*meshDenominator (sh N) (reportHeightDivisions (sh R)))) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,
        subst_leftNumerator,subst_meshDenominator,subst_reportHeightDivisions] using hL.shift.wk
    have j' : Δ ⊢[PRAAx] lt j
        (rowCount (sh A*meshDenominator (sh N) (reportHeightDivisions (sh R)))
          (sh A*leftNumerator (sh N) (reportHeightDivisions (sh R)) (sh a))) := by
      have p : Δ ⊢[PRAAx] lt j (sh T) := Prf.hyp0
      simpa only [T,S,L,M,sh,Syn.shift,PTm.subst_mul,subst_rowCount,subst_leftNumerator,
        subst_meshDenominator,subst_reportHeightDivisions] using p
    have b' : Δ ⊢[PRAAx] le (findMark (sh q) (sh J) (sh R) (sh atop) (sh abot))
        (reportHeightDivisions (sh R)) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_findMark,subst_reportHeightDivisions] using hb.shift.wk
    have left := actual_cost_at (Γ := Δ) (sh J) (sh R) (sh m) (sh V) j top
    have eqI : Δ ⊢[PRAAx] quo (sh C+j) (sh D) ≐ I := by
      unfold I coarseIndex
      simp only [C,D,F,M,sh,Syn.shift,PTm.subst_mul,PTm.subst_num,PTm.subst_zero,PTm.subst_succ,
        subst_reportHeightDivisions,one,two]
      exact .eqRefl _
    have right := (repeat_offset_at (Γ := Δ) f (sh D) (sh C) (sh y) j).eqTrans
      (congrInst2 f eqI (.eqRefl _))
    have rr := (PairedSum.mix_at (Γ := Δ) (reportCostBody top) t I
      (pairT (diskData (sh J) (sh R) (sh m)) (sh b)) (sh E)).eqTrans
        (congrAdd (report_cost_at (sh J) (sh R) (sh m) (sh b) I top)
          (show Δ ⊢[PRAAx] inst2 t I (sh E) ≐ sh E by change Δ ⊢[PRAAx] inst2 (var 1) I (sh E) ≐ sh E; simp [inst2]; exact .eqRefl _))
    have rr' := (by simpa only [y,f,sh,Syn.shift,subst_pairT,subst_diskData] using rr :
      Δ ⊢[PRAAx] inst2 f I (sh y) ≐
        rowTotal (sh J) (sh R) (sh m) (valueRounding (sh R))
          (reportPoint (sh J) (sh R) (sh b) (quadratureCount (sh R)) I top) top+sh E)
    have core := marked_row_cost_le_report (sh q) (sh J) (sh R) (sh N) (sh a) (sh m)
      (sh atop) (sh abot) (sh A) j top (Order.shift_one_le hA).wk (Order.shift_one_le hN).wk l' j' b'
    have core' : Δ ⊢[PRAAx] le (rowTotal (sh J) (sh R) (sh m) (valueRounding (sh R)) (entry (sh V) j) top)
        (rowTotal (sh J) (sh R) (sh m) (valueRounding (sh R))
          (reportPoint (sh J) (sh R) (sh b) (quadratureCount (sh R)) I top) top+sh E) := by
      simpa only [Δ,V,S,L,U,M,b,I,E,sh,Syn.shift,subst_queryRows,subst_query_ready,PTm.subst_mul,
        PTm.subst_zero,PTm.subst_succ,subst_meshDenominator,subst_leftNumerator,subst_heightNumerator,
        subst_reportHeightDivisions,subst_findMark,subst_diskCount] using core
    simpa only [Δ,j,sh,Syn.shift,subst_pairT,subst_diskData,subst_repeatOffsetData] using
      le_congr left.eqSymm (right.eqTrans rr').eqSymm core'
  have cost := (PairedSum.sum_mix (Γ := Γ) (reportCostBody top) t Q (pairT (diskData J R m) b) E).eqTrans
    (congrAdd (report_cost_sum J R m b top) (sum_const_param Q E))
  exact le_trans step (le_congr (.eqRefl _) (congrMul (.eqRefl _) cost)
    (sum_repeat_offset_le f Q D C T y hD len))


open RetainedHorizontalReturnedCost (returnedColumnCost selectedPoleCost column_cost_at inside_cost_at
  subst_columnCostData subst_totalCostData subst_maskData)
open RetainedSelectedMeshSchedule (safetyDenominator)
open RetainedHorizontalCostSample (roundedNumerator subst_roundedNumerator)
open GaussianRationalMetric (qsub subst_qsub)

private def gridCost (top : Bool) : PTm 3 :=
  let h := fstT (var 2)
  let p := fstT h
  let J := fstT p
  let R := sndT p
  let w := sndT (var 2)
  let r := entry R (var 1)
  diskBit J R (sndT h) r top *
    roundedNumerator (sndT w) (safetyDenominator R) (qsub (entry (fstT w) (var 0)) r)

private def gridCostData (J R a V W : PTm n) : PTm n :=
  pairT (diskData J R a) (pairT V W)

ipra_subst gridCostData [subst_diskData]

private theorem grid_cost_at (J R a V W i k : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst3 (gridCost top) i k (gridCostData J R a V W) ≐
      diskBit J R a (entry R k) top *
        roundedNumerator W (safetyDenominator R) (qsub (entry V i) (entry R k)) := by
  simp only [inst3,gridCost,PTm.subst_mul,RetainedHorizontalCostDiskMask.subst_diskBit,subst_entry,
    subst_roundedNumerator,subst_safetyDenominator,subst_qsub,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  have h := fst_pair (Γ := Γ) (diskData J R a) (pairT V W)
  have w := snd_pair (Γ := Γ) (diskData J R a) (pairT V W)
  refine congrMul ?_ ?_
  · ipra_congr (diskBit (var 0) (var 1) (var 2) (entry (var 1) (var 3)) top : PTm 4)
      with [h.fstE.fstE,h.fstE.sndE,h.sndE,.eqRefl k] using [gridCostData,diskData]
  · ipra_congr (roundedNumerator (var 0) (safetyDenominator (var 1))
      (qsub (entry (var 2) (var 3)) (entry (var 1) (var 4))) : PTm 5)
      with [w.sndE,h.fstE.sndE,w.fstE,.eqRefl i,.eqRefl k] using [gridCostData,diskData]

private theorem grid_row_at (J R a V W i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (oB (gridCost top)) i (pairT (length R) (gridCostData J R a V W)) ≐
      rowTotal J R a W (entry V i) top := by
  refine (oB_at (gridCost top) i (length R) (gridCostData J R a V W)).eqTrans ?_
  unfold rowTotal
  refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  let sh (u : PTm n) := Syn.shift u
  let k : PTm (n+1) := var 0
  let Δ := lt k (sh (length R)) :: Γ.map Fm.shift
  let z := gridCostData (sh J) (sh R) (sh a) (sh V) (sh W)
  have read : Δ ⊢[PRAAx] inst2 (rowB (gridCost top)) k (pairT (sh i) z) ≐ inst3 (gridCost top) (sh i) k z := by
    rw [inst2_rowB]
    exact congrInst3 _ (fst_pair _ _) (.eqRefl _) (snd_pair _ _)
  simpa only [Δ,k,z,sh,Syn.shift,subst_pairT,subst_gridCostData,subst_rowData,subst_entry] using
    (read.eqTrans (grid_cost_at (sh J) (sh R) (sh a) (sh V) (sh W) (sh i) k top)).eqTrans
      (row_body_at (sh J) (sh R) (sh a) (sh W) (entry (sh V) (sh i)) k top).eqSymm

private theorem grid_column_at (J R a V W M k : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (pB (gridCost top)) k (pairT M (gridCostData J R a V W)) ≐
      diskBit J R a (entry R k) top * returnedColumnCost R V k M W (safetyDenominator R) := by
  refine (pB_at (gridCost top) k M (gridCostData J R a V W)).eqTrans ?_
  unfold returnedColumnCost
  refine sum_scale_bounded _ _ _ _ _ _ (.allI (.impI ?_))
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh M) :: Γ.map Fm.shift
  let z := gridCostData (sh J) (sh R) (sh a) (sh V) (sh W)
  have read : Δ ⊢[PRAAx] inst2 (colB (gridCost top)) i (pairT (sh k) z) ≐ inst3 (gridCost top) i (sh k) z := by
    rw [inst2_colB]
    exact congrInst3 _ (.eqRefl _) (fst_pair _ _) (snd_pair _ _)
  simpa only [Δ,i,z,sh,Syn.shift,subst_pairT,subst_gridCostData,subst_columnCostData,subst_entry,
    subst_safetyDenominator,RetainedHorizontalCostDiskMask.subst_diskBit] using
    (read.eqTrans (grid_cost_at (sh J) (sh R) (sh a) (sh V) (sh W) i (sh k) top)).eqTrans
      (congrMul (.eqRefl _) (column_cost_at (sh V) (entry (sh R) (sh k)) (sh W)
        (safetyDenominator (sh R)) i).eqSymm)

/-- The two orders of summation read the same original clipped costs and
use the same disk membership predicate for every root occurrence. -/
theorem actual_rows_cost_eq_selected (J R a V M : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] actualRowsCost J R a V M top ≐ selectedPoleCost J R a V M (valueRounding R)
      (safetyDenominator R) top := by
  let z := gridCostData J R a V (valueRounding R)
  have row : Γ ⊢[PRAAx] actualRowsCost J R a V M top ≐
      ap2 (sumF (oB (gridCost top))) M (pairT (length R) z) := by
    unfold actualRowsCost
    refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let sh (u : PTm n) := Syn.shift u
    let Δ := lt (var 0) (sh M) :: Γ.map Fm.shift
    simpa only [Δ,z,sh,Syn.shift,subst_pairT,subst_length,subst_gridCostData,subst_diskData,
      subst_valueRounding] using
      (actual_cost_at (Γ := Δ) (sh J) (sh R) (sh a) (sh V) (var 0) top).eqTrans
        (grid_row_at (sh J) (sh R) (sh a) (sh V) (valueRounding (sh R)) (var 0) top).eqSymm
  have col : Γ ⊢[PRAAx] ap2 (sumF (pB (gridCost top))) (length R) (pairT M z) ≐
      selectedPoleCost J R a V M (valueRounding R) (safetyDenominator R) top := by
    unfold selectedPoleCost
    refine sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let sh (u : PTm n) := Syn.shift u
    let Δ := lt (var 0) (sh (length R)) :: Γ.map Fm.shift
    simpa only [Δ,z,sh,Syn.shift,subst_pairT,subst_gridCostData,subst_diskData,subst_valueRounding,
      subst_safetyDenominator,subst_maskData,subst_totalCostData] using
      (grid_column_at (Γ := Δ) (sh J) (sh R) (sh a) (sh V) (valueRounding (sh R))
        (sh M) (var 0) top).eqTrans
        (inside_cost_at (sh J) (sh R) (sh a) (sh V) (sh M) (valueRounding (sh R))
          (safetyDenominator (sh R)) (var 0) top).eqSymm
  exact row.eqTrans ((fubini (gridCost top) M (length R) z).eqTrans col)


/-- The original report score pays the exact masked cost used by the
selected part of the returned-root fold. -/
theorem marked_selected_cost_le_report (q J R N a m atop abot A : PTm n) (top : Bool)
    (hA : Γ ⊢[PRAAx] le one A) (hN : Γ ⊢[PRAAx] le one N)
    (hL : let M := reportHeightDivisions R
      Γ ⊢[PRAAx] le (A*leftNumerator N M a) (two*(A*meshDenominator N M)))
    (hb : Γ ⊢[PRAAx] le (findMark q J R atop abot) (reportHeightDivisions R)) :
    let b := findMark q J R atop abot
    let M := reportHeightDivisions R
    let S := A*meshDenominator N M
    let L := A*leftNumerator N M a
    let U := A*heightNumerator J N M b
    let V := queryRows J S L (if top then U else zero) (if top then zero else U)
    let Q := quadratureCount R
    Γ ⊢[PRAAx] le (selectedPoleCost J R m V (rowCount S L) (valueRounding R) (safetyDenominator R) top)
      ((num 7*(A*two*N))*(sideTotal J R m b Q (valueRounding R) top+Q*(two*diskCount J R m top))) :=
  le_congr (actual_rows_cost_eq_selected _ _ _ _ _ top) (.eqRefl _)
    (marked_rows_cost_le_report q J R N a m atop abot A top hA hN hL hb)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalReportCostAggregation
