import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedPrincipalCrossedRootCharge

/-! Pay the sum on the original occurrence index by its two signed-bin folds. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootWeightSum

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open RetainedCrossedRootBin (binIndex bin_sign crossed_bin_bounds)
open RetainedCrossedRootBinMask (mask data subst_data mask_at assigned_bit_iff subst_binIndex)
open RetainedInteriorRootSquare (strictInterior)
open RetainedLeftBinDiskCount (binCount)
open RetainedLeftBinWeights (weightNumerator subst_weightNumerator)
open RetainedLeftWeightedScore (weightedChargeBody weightedChargeMass weighted_charge_at)
open RetainedPrincipalCrossedRootCharge (countBody countData subst_countData count_body_at weightedCounts)
open RetainedRectangleRootSelection (crossingBit crossing_bit_cases subst_crossingBit)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dataWithWeights (J H S X U R : PTm n) : PTm n := pairT (pairT J H) (countData J S X U R)

ipra_subst dataWithWeights [subst_countData]

private def weightedMask (J H S X U R i j : PTm n) (top : Bool) : PTm n :=
  weightNumerator J H j*inst2 (mask top) i (data J S X U R j)

ipra_subst weightedMask [subst_weightNumerator, subst_data, subst_inst2]

def maskMatrix (top : Bool) : PTm 3 :=
  let f := fstT (var 2)
  let g := sndT (var 2)
  let a := fstT g
  let b := fstT (sndT g)
  let c := sndT (sndT g)
  weightedMask (fstT f) (sndT f) (sndT a) (fstT b) (sndT b) c (var 0) (var 1) top

theorem mask_matrix_at (J H S X U R i j : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst3 (maskMatrix top) i j (dataWithWeights J H S X U R) ≐ weightedMask J H S X U R i j top := by
  simp only [maskMatrix,inst3,subst_weightedMask,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  let d := countData J S X U R
  have f := fst_pair (Γ := Γ) (pairT J H) d
  have g := snd_pair (Γ := Γ) (pairT J H) d
  have a := g.fstE
  have rem := g.sndE
  have b := rem.fstE
  ipra_congr (weightedMask (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) top : PTm 8)
    with [f.fstE,f.sndE,a.sndE,b.fstE,b.sndE,rem.sndE,.eqRefl i,.eqRefl j] using [dataWithWeights,subst_weightedMask]

private theorem weighted_column (J H S X U R j : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (pB (maskMatrix top)) j (pairT (length R) (dataWithWeights J H S X U R)) ≐
      (weightNumerator J H j)*binCount (mask top) R (data J S X U R j) := by
  let x := dataWithWeights J H S X U R
  refine (pB_at (maskMatrix top) j (length R) x).eqTrans
    (sum_scale_bounded (colB (maskMatrix top)) (mask top) (length R) (weightNumerator J H j)
      (data J S X U R j) (pairT j x) (.allI (.impI ?_)))
  let s (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (s (length R)) :: Γ.map Fm.shift
  let x' := dataWithWeights (s J) (s H) (s S) (s X) (s U) (s R)
  have cell : Δ ⊢[PRAAx] inst2 (colB (maskMatrix top)) i (pairT (s j) x') ≐
      weightedMask (s J) (s H) (s S) (s X) (s U) (s R) i (s j) top := by
    rw [inst2_colB]
    exact (congrInst3 (maskMatrix top) (.eqRefl _) (fst_pair _ _) (snd_pair _ _)).eqTrans
      (mask_matrix_at (s J) (s H) (s S) (s X) (s U) (s R) i (s j) top)
  simpa only [s,i,x,x',Δ,Syn.shift,subst_pairT,subst_dataWithWeights,subst_data,subst_weightNumerator,weightedMask] using cell

/-- Finite row/column reindexing with the exact original signed weight. -/
theorem matrix_at_weighted_count (J H S X U R : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] ap2 (sumF (oB (maskMatrix top))) (length R) (pairT (succ J) (dataWithWeights J H S X U R)) ≐
      weightedCounts J H S X U R top := by
  let x := dataWithWeights J H S X U R
  refine (fubini (maskMatrix top) (length R) (succ J) x).eqTrans
    (sum_congr_bounded (pB (maskMatrix top)) (weightedChargeBody (countBody top)) (pairT (length R) x)
      x (succ J) (.allI (.impI ?_)))
  let s (u : PTm n) := Syn.shift u
  let j : PTm (n+1) := var 0
  let Δ := lt j (s (succ J)) :: Γ.map Fm.shift
  let x' := dataWithWeights (s J) (s H) (s S) (s X) (s U) (s R)
  have col := weighted_column (Γ := Δ) (s J) (s H) (s S) (s X) (s U) (s R) j top
  have read := (weighted_charge_at (Γ := Δ) (countBody top) (s J) (s H) (countData (s J) (s S) (s X) (s U) (s R)) j).eqTrans
    (congrMul (.eqRefl _) (count_body_at (s J) (s S) (s X) (s U) (s R) j top))
  have eq : Δ ⊢[PRAAx] inst2 (pB (maskMatrix top)) j (pairT (length (s R)) x') ≐
      inst2 (weightedChargeBody (countBody top)) j x' := col.eqTrans read.eqSymm
  simpa only [s,j,x,x',Δ,Syn.shift,subst_pairT,subst_length,subst_dataWithWeights] using eq

def occurrenceWeight (J H S X U r : PTm n) : PTm n := crossingBit J S X U r * weightNumerator J H (binIndex r)

ipra_subst occurrenceWeight [subst_crossingBit,subst_weightNumerator,subst_binIndex]

def occurrenceBody : PTm 2 :=
  let f := fstT (var 1)
  let g := sndT (var 1)
  let a := fstT g
  let b := fstT (sndT g)
  let r := entry (sndT (sndT g)) (var 0)
  occurrenceWeight (fstT f) (sndT f) (sndT a) (fstT b) (sndT b) r

theorem occurrence_at (J H S X U R i : PTm n) :
    Γ ⊢[PRAAx] inst2 occurrenceBody i (dataWithWeights J H S X U R) ≐ occurrenceWeight J H S X U (entry R i) := by
  simp only [occurrenceBody,inst2,subst_occurrenceWeight,subst_entry,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  let d := countData J S X U R
  have f := fst_pair (Γ := Γ) (pairT J H) d
  have g := snd_pair (Γ := Γ) (pairT J H) d
  have a := g.fstE
  have rem := g.sndE
  have b := rem.fstE
  ipra_congr (occurrenceWeight (var 0) (var 1) (var 2) (var 3) (var 4) (entry (var 5) (var 6)) : PTm 7)
    with [f.fstE,f.sndE,a.sndE,b.fstE,b.sndE,rem.sndE,.eqRefl i] using [dataWithWeights,subst_occurrenceWeight,subst_entry]

private theorem contribution_in_bin (J H S X U R i : PTm n) (top : Bool)
    (hb : Γ ⊢[PRAAx] lt (binIndex (entry R i)) (succ J))
    (hit : Γ ⊢[PRAAx] RetainedCrossedRootBinMask.assignedBit J S X U (entry R i) (binIndex (entry R i)) top ≐ one) :
    Γ ⊢[PRAAx] le (weightNumerator J H (binIndex (entry R i)))
      (inst2 (oB (maskMatrix top)) i (pairT (succ J) (dataWithWeights J H S X U R))) := by
  let x := dataWithWeights J H S X U R
  let j := binIndex (entry R i)
  let A := maskMatrix top
  have c : Γ ⊢[PRAAx] inst2 (rowB A) j (pairT i x) ≐ weightNumerator J H j := by
    rw [inst2_rowB]
    refine (congrInst3 A (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans
      ((mask_matrix_at J H S X U R i j top).eqTrans ?_)
    exact (congrMul (.eqRefl _) ((mask_at J S X U R j i top).eqTrans hit)).eqTrans (Common.mul_one_right _)
  exact le_congr c (oB_at A i (succ J) x).eqSymm (term_le_sum (rowB A) (x := pairT i x) hb)

private theorem occurrence_le_bin_pair (J H S X U R i : PTm n)
    (hU : Γ ⊢[PRAAx] le U (S*succ J))
    (strict : Γ ⊢[PRAAx] crossingBit J S X U (entry R i) ≐ one ⟶ strictInterior J S X U (entry R i)) :
    let x := pairT (succ J) (dataWithWeights J H S X U R)
    Γ ⊢[PRAAx] le (inst2 occurrenceBody i (dataWithWeights J H S X U R))
      (inst2 (oB (maskMatrix true)) i x+inst2 (oB (maskMatrix false)) i x) := by
  intro x
  let r := entry R i
  let A := inst2 (oB (maskMatrix true)) i x
  let B := inst2 (oB (maskMatrix false)) i x
  have read := occurrence_at (Γ := Γ) J H S X U R i
  refine .orE (crossing_bit_cases J S X U r) ?_ ?_
  · exact le_congr (read.wk.eqTrans ((congrMul Prf.hyp0 (.eqRefl _)).eqTrans (zero_mul _))).eqSymm
      (.eqRefl _) (zero_le _)
  · let Δ := (crossingBit J S X U r ≐ one) :: Γ
    have hit : Δ ⊢[PRAAx] crossingBit J S X U r ≐ one := Prf.hyp0
    have hb := Common.lt_succ_of_le (crossed_bin_bounds J S X U r hU.wk (strict.wk.impE hit)).andE₁
    have src : Δ ⊢[PRAAx] inst2 occurrenceBody i (dataWithWeights J H S X U R) ≐ weightNumerator J H (binIndex r) :=
      read.wk.eqTrans ((congrMul hit (.eqRefl _)).eqTrans (one_mul _))
    refine le_congr src.eqSymm (.eqRefl _) (.orE (bin_sign (Γ := Δ) r) ?_ ?_)
    · refine le_trans (contribution_in_bin J H S X U R i false hb.wk ?_) (le_add_left B A)
      exact (assigned_bit_iff J S X U r (binIndex r) false).iffMpr
        (.andI hit.wk (.andI (.eqRefl _) (Prf.andE₂ Prf.hyp0)))
    · refine le_trans (contribution_in_bin J H S X U R i true hb.wk ?_) (le_add_right A B)
      exact (assigned_bit_iff J S X U r (binIndex r) true).iffMpr
        (.andI hit.wk (.andI (.eqRefl _) (Prf.andE₂ Prf.hyp0)))

/-- The residue occurrence fold is paid by the total of its two original weighted bin counts. -/
theorem occurrence_weight_sum_le (J H S X U R : PTm n) (hU : Γ ⊢[PRAAx] le U (S*succ J))
    (strict : Γ ⊢[PRAAx] .all (lt (var 0) (length (Syn.shift R)) ⟶
      (crossingBit (Syn.shift J) (Syn.shift S) (Syn.shift X) (Syn.shift U) (entry (Syn.shift R) (var 0)) ≐ one ⟶
        strictInterior (Syn.shift J) (Syn.shift S) (Syn.shift X) (Syn.shift U) (entry (Syn.shift R) (var 0))))) :
    Γ ⊢[PRAAx] le (ap2 (sumF occurrenceBody) (length R) (dataWithWeights J H S X U R))
      (weightedCounts J H S X U R true+weightedCounts J H S X U R false) := by
  let x := dataWithWeights J H S X U R
  let y := pairT (succ J) x
  let A := oB (maskMatrix true)
  let B := oB (maskMatrix false)
  let a := ap2 (sumF A) (length R) y
  let b := ap2 (sumF B) (length R) y
  have cap := sum_scaled_le_weighted_pair (Γ := Γ) occurrenceBody A B one one one x y y (length R)
  refine le_congr (one_mul _)
    ((congrAdd (one_mul a) (one_mul b)).eqTrans
      (congrAdd (matrix_at_weighted_count J H S X U R true) (matrix_at_weighted_count J H S X U R false)))
    (cap (.allI (.impI ?_)))
  let s (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (s R)) :: Γ.map Fm.shift
  let x' := dataWithWeights (s J) (s H) (s S) (s X) (s U) (s R)
  let y' := pairT (succ (s J)) x'
  have hU' : Δ ⊢[PRAAx] le (s U) (s S*succ (s J)) :=
    by simpa only [Δ,s,Fm.shift,Syn.shift,subst_le,PTm.subst_mul,PTm.subst_succ] using hU.shift.wk
  have within := strict.allOpen.wk.impE (Prf.hyp0 : Δ ⊢[PRAAx] lt i (length (s R)))
  have pay := occurrence_le_bin_pair (s J) (s H) (s S) (s X) (s U) (s R) i hU' within
  have scaled : Δ ⊢[PRAAx] le (one*inst2 occurrenceBody i x') (one*inst2 A i y'+one*inst2 B i y') :=
    le_congr (one_mul _).eqSymm (congrAdd (one_mul _) (one_mul _)).eqSymm pay
  simpa only [Δ,s,i,x,y,x',y',Syn.shift,one,PTm.subst_succ,PTm.subst_zero,subst_dataWithWeights,subst_pairT,subst_length] using scaled

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCrossedRootWeightSum
