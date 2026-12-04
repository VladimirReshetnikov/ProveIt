import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalCostBoxCount
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.NaturalDyadicCostLayers
import IPRADerivations.Core.Fubini

/-!
# Dyadic layers of the original horizontal pole-cost box

Apply the scalar cost majorization to each literal height row. The
two-dimensional sum identity then groups the weighted row counts by
threshold. Every strict threshold test is the one already counted on
the original box.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalCostDyadicLayers

open_ipra
open LeanProofs.IPRA.Analysis.NaturalDyadicCostLayers (threshold mark mark_one mark_zero mark_at tailCount
  massLayerBody mass_layer_at layerData cost_mass_le_dyadic_layers subst_mark subst_threshold subst_layerData)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open RetainedSelectedMeshSchedule (reportHeightDivisions safetyDenominator)
open RetainedHorizontalPassingMark (quadratureCount valueRounding)
open RetainedHorizontalCostSample (rounded_numerator_spec)
open RetainedHorizontalCostBoxes (poleAt)
open RetainedHorizontalCostBoxCount (boxData largeBit largeMatrix largeCount
  large_bit_one_iff large_matrix_at subst_boxData subst_poleAt
  subst_quadratureCount subst_valueRounding)
open RetainedHorizontalForbiddenHeight (subst_reportHeightDivisions)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def poleData (J R r : PTm n) : PTm n := pairT (pairT J R) r

/-- The entries are exactly the original rounded pole samples. -/
def poleMatrix (top : Bool) : PTm 3 :=
  let p := fstT (var 2)
  poleAt (fstT p) (sndT p) (var 0) (var 1) (sndT (var 2)) top

/-- The original two-dimensional cost sum over all heights and real nodes. -/
def poleMass (J R r : PTm n) (top : Bool) : PTm n :=
  ap2 (sumF (oB (poleMatrix top))) (succ (reportHeightDivisions R))
    (pairT (quadratureCount R) (poleData J R r))

ipra_subst poleData [subst_pairT]
ipra_subst largeCount [subst_reportHeightDivisions, subst_quadratureCount, subst_boxData]

theorem pole_matrix_at (J R r b i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst3 (poleMatrix top) b i (poleData J R r) ≐ poleAt J R b i r top := by
  have p := fst_pair (Γ := Γ) (pairT J R) r
  simp only [poleMatrix, inst3, subst_poleAt, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  ipra_congr (poleAt (var 0) (var 1) (var 2) (var 3) (var 4) top : PTm 5)
    with [p.fstE, p.sndE, .eqRefl b, .eqRefl i, snd_pair (pairT J R) r] using [subst_poleAt, poleData]

private theorem pole_row_at (J R r b i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (rowB (poleMatrix top)) i (pairT b (poleData J R r)) ≐ poleAt J R b i r top := by
  rw [inst2_rowB]
  exact (congrInst3 (poleMatrix top) (fst_pair _ _) (.eqRefl i) (snd_pair _ _)).eqTrans
    (pole_matrix_at J R r b i top)

private theorem original_mark (J R r b i T : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] mark (valueRounding R*T) (poleAt J R b i r top) ≐ largeBit J R b i r T top := by
  let bound := valueRounding R*T
  let c := poleAt J R b i r top
  let hit := largeBit J R b i r T top
  have reflect := large_bit_one_iff (Γ := Γ) J R b i r T top
  have cases : Γ ⊢[PRAAx] (hit ≐ zero) ⋎ (hit ≐ one) :=
    LeanProofs.IPRA.Foundations.BoundedSyntax.bit_cases (BFm.lt (var 0) (var 1)) ![bound,c]
  refine .orE (lt_or_le bound c) ?_ ?_
  · exact (mark_one Prf.hyp0).eqTrans (reflect.wk.iffMpr Prf.hyp0).eqSymm
  · have small : le c bound :: Γ ⊢[PRAAx] le c bound := Prf.hyp0
    have clear : le c bound :: Γ ⊢[PRAAx] hit ≐ zero :=
      .orE cases.wk Prf.hyp0 (le_lt_absurd _ small.wk (reflect.wk.wk.iffMp Prf.hyp0))
    exact (mark_zero small).eqTrans clear.eqSymm

private def highRow (J R r b T : PTm n) (top : Bool) : PTm n :=
  ap2 (sumF (rowB (largeMatrix top))) (quadratureCount R) (pairT b (boxData J R r T))

ipra_subst highRow [subst_quadratureCount, subst_boxData]

private theorem tail_count_at_height (J R r b T : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] tailCount (rowB (poleMatrix top)) (quadratureCount R) (valueRounding R*T)
      (pairT b (poleData J R r)) ≐ highRow J R r b T top := by
  let Q := quadratureCount R
  let bdata := pairT b (poleData J R r)
  let x := pairT b (boxData J R r T)
  refine sum_congr_bounded _ _ (pairT (valueRounding R*T) bdata) x Q (.allI (.impI ?_))
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh Q) :: Γ.map Fm.shift
  let A := rowB (poleMatrix top)
  let y := boxData (sh J) (sh R) (sh r) (sh T)
  have m := mark_at (Γ := Δ) A (valueRounding (sh R)*sh T) i (pairT (sh b) (poleData (sh J) (sh R) (sh r)))
  have p := pole_row_at (Γ := Δ) (sh J) (sh R) (sh r) (sh b) i top
  have e : Δ ⊢[PRAAx] mark (valueRounding (sh R)*sh T)
      (inst2 A i (pairT (sh b) (poleData (sh J) (sh R) (sh r)))) ≐
      mark (valueRounding (sh R)*sh T) (poleAt (sh J) (sh R) (sh b) i (sh r) top) := by
    ipra_congr (mark (var 0) (var 1) : PTm 2) with [.eqRefl _, p]
      using [subst_mark]
  have read : Δ ⊢[PRAAx] inst2 (rowB (largeMatrix top)) i (pairT (sh b) y) ≐
      largeBit (sh J) (sh R) (sh b) i (sh r) (sh T) top := by
    rw [inst2_rowB]
    exact (congrInst3 (largeMatrix top) (fst_pair _ _) (.eqRefl i) (snd_pair _ _)).eqTrans
      (large_matrix_at _ _ _ _ _ _ top)
  simpa only [Δ, sh, i, Q, bdata, x, y, A, Syn.shift, subst_pairT, subst_poleData, subst_boxData,
    subst_valueRounding, subst_quadratureCount, PTm.subst_mul] using
    m.eqTrans (e.eqTrans ((original_mark (sh J) (sh R) (sh r) (sh b) i (sh T) top).eqTrans read.eqSymm))

private def weightedRow (J R r b j : PTm n) (top : Bool) : PTm n :=
  threshold (valueRounding R) j*highRow J R r b (pw two j) top

ipra_subst weightedRow [subst_threshold, subst_valueRounding, subst_highRow, pw, one, two]

private def layerMatrix (top : Bool) : PTm 3 :=
  let p := fstT (var 2)
  weightedRow (fstT p) (sndT p) (sndT (var 2)) (var 0) (var 1) top

private theorem layer_matrix_at (J R r b j : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst3 (layerMatrix top) b j (poleData J R r) ≐ weightedRow J R r b j top := by
  have p := fst_pair (Γ := Γ) (pairT J R) r
  simp only [layerMatrix, inst3, subst_weightedRow, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  ipra_congr (weightedRow (var 0) (var 1) (var 2) (var 3) (var 4) top : PTm 5)
    with [p.fstE, p.sndE, snd_pair (pairT J R) r, .eqRefl b, .eqRefl j] using [subst_weightedRow, poleData]

private theorem weighted_dyadic_row (J R r b j : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (massLayerBody (rowB (poleMatrix top))) j
      (layerData (valueRounding R) (quadratureCount R) (pairT b (poleData J R r))) ≐
      inst2 (rowB (layerMatrix top)) j (pairT b (poleData J R r)) := by
  have rep := mass_layer_at (Γ := Γ) (rowB (poleMatrix top)) (valueRounding R) (quadratureCount R)
    (pairT b (poleData J R r)) j
  rw [inst2_rowB]
  have right := (congrInst3 (layerMatrix top) (fst_pair (Γ := Γ) b (poleData J R r))
    (.eqRefl j) (snd_pair b (poleData J R r))).eqTrans (layer_matrix_at J R r b j top)
  exact rep.eqTrans ((congrMul (.eqRefl _) (tail_count_at_height J R r b (pw two j) top)).eqTrans right.eqSymm)

private theorem pole_row_le_layers (J R r b K : PTm n) (top : Bool)
    (hK : Γ ⊢[PRAAx] le (safetyDenominator R) (pw two K)) :
    let x := pairT b (poleData J R r)
    Γ ⊢[PRAAx] le (ap2 (sumF (rowB (poleMatrix top))) (quadratureCount R) x)
      (quadratureCount R*valueRounding R+ap2 (sumF (rowB (layerMatrix top))) K x) := by
  intro x
  let A := rowB (poleMatrix top)
  let d := layerData (valueRounding R) (quadratureCount R) x
  have costs : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (quadratureCount R)) ⟶
      le (inst2 A (var 0) (Syn.shift x)) (Syn.shift (valueRounding R*safetyDenominator R))) := by
    refine .allI (.impI ?_)
    let sh (u : PTm n) := Syn.shift u
    simpa only [x, A, sh, Syn.shift, subst_poleData, subst_pairT, subst_valueRounding,
      RetainedHorizontalForbiddenHeight.subst_safetyDenominator, PTm.subst_mul] using
      le_congr (pole_row_at (sh J) (sh R) (sh r) (sh b) (var 0) top).eqSymm (.eqRefl _)
        ((rounded_numerator_spec (valueRounding (sh R)) (safetyDenominator (sh R))
          _).andE₂)
  have same : Γ ⊢[PRAAx] ap2 (sumF (massLayerBody A)) K d ≐ ap2 (sumF (rowB (layerMatrix top))) K x := by
    refine sum_congr_bounded _ _ d x K (.allI (.impI ?_))
    simpa only [A, d, x, Syn.shift, subst_layerData, subst_valueRounding,
      subst_quadratureCount, subst_pairT, subst_poleData] using
      weighted_dyadic_row (Syn.shift J) (Syn.shift R) (Syn.shift r) (Syn.shift b) (var 0) top
  exact le_congr (.eqRefl _) (congrAdd (.eqRefl _) same)
    (cost_mass_le_dyadic_layers A (quadratureCount R) (valueRounding R) (safetyDenominator R) K x hK costs)

/-- One dyadic layer of the whole box, using its original strict high count. -/
def layerBody (top : Bool) : PTm 2 :=
  let p := fstT (var 1)
  let R := sndT p
  threshold (valueRounding R) (var 0)*largeCount (fstT p) R (sndT (var 1)) (pw two (var 0)) top

theorem layer_at (J R r j : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (layerBody top) j (poleData J R r) ≐
      threshold (valueRounding R) j*largeCount J R r (pw two j) top := by
  have p := fst_pair (Γ := Γ) (pairT J R) r
  have ht : Γ ⊢[PRAAx] threshold (valueRounding (sndT (fstT (poleData J R r)))) j ≐ threshold (valueRounding R) j := by
    ipra_congr (threshold (valueRounding (var 0)) (var 1) : PTm 2)
      with [p.sndE, .eqRefl j] using [subst_valueRounding, subst_threshold, poleData]
  simp only [layerBody, inst2, PTm.subst_mul, subst_threshold, subst_valueRounding,
    subst_largeCount, subst_fstT, subst_sndT, pw, two, one, PTm.subst_succ, PTm.subst_zero, subst_ap2,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine congrMul ht ?_
  ipra_congr (largeCount (var 0) (var 1) (var 2) (var 3) top : PTm 4)
    with [p.fstE, p.sndE, snd_pair (pairT J R) r, .eqRefl (pw two j)] using [subst_largeCount, poleData, pw, two, one]

private theorem layer_column (J R r j : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (pB (layerMatrix top)) j (pairT (succ (reportHeightDivisions R)) (poleData J R r)) ≐
      inst2 (layerBody top) j (poleData J R r) := by
  let N := succ (reportHeightDivisions R)
  let x := poleData J R r
  let T := pw two j
  let z := pairT (quadratureCount R) (boxData J R r T)
  let scale := threshold (valueRounding R) j
  refine (pB_at _ j N x).eqTrans ?_
  refine (sum_scale_bounded (colB (layerMatrix top)) (oB (largeMatrix top)) N scale z (pairT j x)
    (.allI (.impI ?_))).eqTrans (layer_at J R r j top).eqSymm
  let sh (h : PTm n) := Syn.shift h
  let b : PTm (n+1) := var 0
  let Δ := lt b (sh N) :: Γ.map Fm.shift
  let d := poleData (sh J) (sh R) (sh r)
  have atCol : Δ ⊢[PRAAx] inst2 (colB (layerMatrix top)) b (pairT (sh j) d) ≐
      weightedRow (sh J) (sh R) (sh r) b (sh j) top := by
    rw [inst2_colB]
    exact (congrInst3 (layerMatrix top) (.eqRefl b) (fst_pair _ _) (snd_pair _ _)).eqTrans
      (layer_matrix_at _ _ _ _ _ top)
  have count := oB_at (Γ := Δ) (largeMatrix top) b (quadratureCount (sh R))
    (boxData (sh J) (sh R) (sh r) (pw two (sh j)))
  simpa only [Δ, sh, b, d, x, z, T, scale, Syn.shift, subst_pairT, subst_poleData, subst_boxData,
    subst_quadratureCount, subst_valueRounding, subst_threshold,
    pw, one, two, PTm.subst_succ, PTm.subst_zero, subst_ap2] using
    atCol.eqTrans (congrMul (.eqRefl (threshold (valueRounding (sh R)) (sh j))) count.eqSymm)

/-- The literal two-dimensional pole sum is bounded by the base rectangle
and by its whole-box strict exceedance counts at the dyadic thresholds. -/
theorem pole_mass_le_dyadic_layers (J R r K : PTm n) (top : Bool)
    (hK : Γ ⊢[PRAAx] le (safetyDenominator R) (pw two K)) :
    Γ ⊢[PRAAx] le (poleMass J R r top)
      (succ (reportHeightDivisions R)*(quadratureCount R*valueRounding R)+
        ap2 (sumF (layerBody top)) K (poleData J R r)) := by
  let N := succ (reportHeightDivisions R)
  let Q := quadratureCount R
  let W := valueRounding R
  let d := poleData J R r
  let A := oB (poleMatrix top)
  let L := oB (layerMatrix top)
  have rows : Γ ⊢[PRAAx] le (poleMass J R r top)
      (N*(Q*W)+ap2 (sumF L) N (pairT K d)) := by
    refine le_congr (one_mul _) (congrAdd ?_ (one_mul _))
      (sum_scaled_le_weighted_pair A (var 1) L one one one (pairT Q d) (Q*W) (pairT K d) N (.allI (.impI ?_)))
    · exact (one_mul _).eqTrans (sum_const_param _ _)
    let sh (h : PTm n) := Syn.shift h
    let b : PTm (n+1) := var 0
    let Δ := lt b (sh N) :: Γ.map Fm.shift
    let x := poleData (sh J) (sh R) (sh r)
    have guard : Δ ⊢[PRAAx] le (safetyDenominator (sh R)) (pw two (sh K)) := by
      simpa only [Δ, sh, Fm.shift, Syn.shift, subst_le, RetainedHorizontalForbiddenHeight.subst_safetyDenominator,
        pw, subst_ap2, two, one, PTm.subst_succ, PTm.subst_zero] using hK.shift.wk
    have row := pole_row_le_layers (sh J) (sh R) (sh r) b (sh K) top guard
    have left := (congrMul (.eqRefl (one : PTm (n+1))) (oB_at (Γ := Δ) (poleMatrix top) b
      (quadratureCount (sh R)) x)).eqTrans (one_mul _)
    have right := (congrMul (.eqRefl (one : PTm (n+1))) (oB_at (Γ := Δ) (layerMatrix top) b
      (sh K) x)).eqTrans (one_mul _)
    simpa only [Δ, sh, b, x, A, L, Q, W, d, Syn.shift, subst_pairT, subst_quadratureCount, subst_valueRounding,
      subst_poleData, PTm.subst_mul, PTm.subst_succ, PTm.subst_zero,
      inst2, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one] using
      le_congr left.eqSymm (congrAdd (one_mul _).eqSymm right.eqSymm) row
  have collect : Γ ⊢[PRAAx] ap2 (sumF L) N (pairT K d) ≐
      ap2 (sumF (layerBody top)) K d := by
    refine (fubini (layerMatrix top) N K d).eqTrans (sum_congr_bounded _ _ (pairT N d) d K (.allI (.impI ?_)))
    simpa only [N, d, Syn.shift, subst_poleData, subst_reportHeightDivisions, subst_pairT, PTm.subst_succ] using
      layer_column (Syn.shift J) (Syn.shift R) (Syn.shift r) (var 0) top
  exact le_congr (.eqRefl _) (congrAdd (.eqRefl _) collect) rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalCostDyadicLayers
