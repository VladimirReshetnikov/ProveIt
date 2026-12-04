import IPRADerivations.AnalyticNumberTheory.GRH.RetainedLeftPoleBoxCount
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.NaturalDyadicCostLayers
import IPRADerivations.Core.BlockSum

/-!
# Dyadic layers of the original signed left-bin grid

Flatten the prescribed rectangle into its row order, apply the finite
cost majorization there, and read every layer back as the exact strict
exceedance count on the rectangle.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftPoleDyadicLayers

open_ipra
open LeanProofs.IPRA.Foundations.BoundedSyntax (ltBit lt_bit_cases lt_bit_one_iff)
open LeanProofs.IPRA.Analysis.NaturalDyadicCostLayers
  (threshold subst_threshold mark mark_one mark_zero subst_mark markBody mark_at tailCount
   massLayerBody mass_layer_at layerData subst_layerData cost_mass_le_dyadic_layers)
open RetainedSelectedMeshSchedule (reportHeightDivisions safetyDenominator)
open RetainedHorizontalForbiddenHeight (subst_reportHeightDivisions subst_safetyDenominator)
open RetainedHorizontalPassingMark (valueRounding)
open RetainedHorizontalCostBoxCount (subst_valueRounding)
open RetainedHorizontalCostSample (rounded_numerator_spec)
open RetainedHorizontalCostGridBounds (mesh_positive)
open RetainedLeftPoleGrid (poleAt subst_poleAt largeBit large_bit_cases large_bit_one_iff)
open RetainedLeftPoleBoxCount (countData subst_countData largeCount largeMatrix large_matrix_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def costData (J j R N r : PTm n) : PTm n :=
  pairT (pairT J j) (pairT (pairT R N) r)

ipra_subst costData

private def costMatrix (top : Bool) : PTm 3 :=
  let x := fstT (var 2)
  let y := sndT (var 2)
  let z := fstT y
  poleAt (fstT x) (sndT x) (fstT z) (sndT z) (var 0) (var 1) (sndT y) top

private theorem cost_matrix_at (J j R N a i r : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst3 (costMatrix top) a i (costData J j R N r) ≐ poleAt J j R N a i r top := by
  simp only [costMatrix, inst3, subst_poleAt, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have p := fst_pair (Γ := Γ) (pairT J j) (pairT (pairT R N) r)
  have q := snd_pair (Γ := Γ) (pairT J j) (pairT (pairT R N) r)
  ipra_congr (poleAt (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) top : PTm 7)
    with [p.fstE, p.sndE, q.fstE.fstE, q.fstE.sndE, .eqRefl a, .eqRefl i, q.sndE]
    using [costData, subst_poleAt]

/-- The literal sum over all selection marks and all ordinate nodes. -/
def poleMass (J j R N r : PTm n) (top : Bool) : PTm n :=
  ap2 (sumF (oB (costMatrix top))) (succ N) (pairT (reportHeightDivisions R) (costData J j R N r))

private theorem mark_eq_ltBit (T c : PTm n) : Γ ⊢[PRAAx] mark T c ≐ ltBit T c := by
  refine .orE (lt_or_le T c) ?_ ?_
  · exact (mark_one Prf.hyp0).eqTrans ((lt_bit_one_iff T c).wk.iffMpr Prf.hyp0).eqSymm
  · have lo : le c T :: Γ ⊢[PRAAx] le c T := Prf.hyp0
    have clear : le c T :: Γ ⊢[PRAAx] ltBit T c ≐ zero :=
      .orE (lt_bit_cases T c) Prf.hyp0 (le_lt_absurd _ lo.wk ((lt_bit_one_iff T c).wk.wk.iffMp Prf.hyp0))
    exact (mark_zero lo).eqTrans clear.eqSymm

private theorem threshold_count (J j R N r T : PTm n) (top : Bool) :
    let Q := reportHeightDivisions R
    Γ ⊢[PRAAx] tailCount (BlockSum.flatB (costMatrix top)) (succ N*Q) (valueRounding R*T)
      (pairT Q (costData J j R N r)) ≐ largeCount J j R N r T top := by
  intro Q
  let x := costData J j R N r
  let y := countData J j R N r T
  let A := BlockSum.flatB (costMatrix top)
  let B := BlockSum.flatB (largeMatrix top)
  let H := succ N*Q
  have flat := BlockSum.flatten (Γ := Γ) (largeMatrix top) (m := succ N) (N := Q) (x := y)
    (Common.pos_of_one_le (mesh_positive R))
  refine (Prf.eqTrans ?_ flat)
  refine sum_congr_bounded (markBody A) B (pairT (valueRounding R*T) (pairT Q x))
    (pairT Q y) H (.allI (.impI ?_))
  let s (u : PTm n) := Syn.shift u
  let Δ := lt (var 0) (s H) :: Γ.map Fm.shift
  let Q' := reportHeightDivisions (s R)
  let X := costData (s J) (s j) (s R) (s N) (s r)
  let Y := countData (s J) (s j) (s R) (s N) (s r) (s T)
  let a := quo (var 0) Q'
  let i := rem (var 0) Q'
  let U := valueRounding (s R)*s T
  have cost := (BlockSum.flat_at (Γ := Δ) (costMatrix top) (var 0) Q' X).eqTrans
    (cost_matrix_at (s J) (s j) (s R) (s N) a i (s r) top)
  have width := (BlockSum.flat_at (Γ := Δ) (largeMatrix top) (var 0) Q' Y).eqTrans
    (large_matrix_at (s J) (s j) (s R) (s N) a i (s r) (s T) top)
  have compare : Δ ⊢[PRAAx] mark U (inst2 A (var 0) (pairT Q' X)) ≐
      mark U (poleAt (s J) (s j) (s R) (s N) a i (s r) top) := by
    ipra_congr (mark (var 0) (var 1) : PTm 2) with [.eqRefl U, cost] using [subst_mark]
  have layer := (mark_at (Γ := Δ) A U (var 0) (pairT Q' X)).eqTrans compare
  simpa only [s, Δ, Q, Q', x, y, X, Y, U, B, Syn.shift, subst_pairT, subst_costData,
    subst_countData, subst_reportHeightDivisions, subst_valueRounding, PTm.subst_mul] using
    layer.eqTrans ((mark_eq_ltBit U _).eqTrans width.eqSymm)

ipra_subst largeCount [subst_reportHeightDivisions, subst_countData, PTm.subst_succ]

/-- The exact mass of a single dyadic layer. -/
def layerCost (J j R N r T : PTm n) (top : Bool) : PTm n :=
  valueRounding R*T*largeCount J j R N r T top

ipra_subst layerCost [subst_valueRounding, subst_largeCount]

def layerBody (top : Bool) : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  let z := fstT y
  layerCost (fstT x) (sndT x) (fstT z) (sndT z) (sndT y) (pw two (var 0)) top

theorem layer_at (J j R N r k : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (layerBody top) k (costData J j R N r) ≐
      layerCost J j R N r (pw two k) top := by
  simp only [layerBody, inst2, subst_layerCost, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, pw, two, PTm.subst_succ, PTm.subst_zero, subst_ap2]
  have p := fst_pair (Γ := Γ) (pairT J j) (pairT (pairT R N) r)
  have q := snd_pair (Γ := Γ) (pairT J j) (pairT (pairT R N) r)
  ipra_congr (layerCost (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) top : PTm 6)
    with [p.fstE, p.sndE, q.fstE.fstE, q.fstE.sndE, q.sndE, .eqRefl (pw two k)]
    using [costData, subst_layerCost, pw, two]

theorem pole_mass_le_dyadic_layers (J j R N r K : PTm n) (top : Bool)
    (hK : Γ ⊢[PRAAx] le (safetyDenominator R) (pw two K)) :
    Γ ⊢[PRAAx] le (poleMass J j R N r top)
      ((succ N*reportHeightDivisions R)*valueRounding R+
        ap2 (sumF (layerBody top)) K (costData J j R N r)) := by
  let Q := reportHeightDivisions R
  let W := valueRounding R
  let H := succ N*Q
  let x := costData J j R N r
  let A := BlockSum.flatB (costMatrix top)
  let d := layerData W H (pairT Q x)
  have flat := BlockSum.flatten (Γ := Γ) (costMatrix top) (m := succ N) (N := Q) (x := x)
    (Common.pos_of_one_le (mesh_positive R))
  have cap : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift H) ⟶
      le (inst2 A (var 0) (Syn.shift (pairT Q x))) (Syn.shift (W*safetyDenominator R))) := by
    refine .allI (.impI ?_)
    let s (u : PTm n) := Syn.shift u
    let Δ := lt (var 0) (s H) :: Γ.map Fm.shift
    let Q' := reportHeightDivisions (s R)
    let X := costData (s J) (s j) (s R) (s N) (s r)
    have read := (BlockSum.flat_at (Γ := Δ) (costMatrix top) (var 0) Q' X).eqTrans
      (cost_matrix_at (s J) (s j) (s R) (s N) (quo (var 0) Q') (rem (var 0) Q') (s r) top)
    simpa only [s, Δ, Q, Q', W, x, X, A, Syn.shift,
      subst_pairT, subst_costData, subst_reportHeightDivisions, subst_valueRounding,
      subst_safetyDenominator, PTm.subst_mul] using le_congr read.eqSymm (.eqRefl _)
        ((rounded_numerator_spec (valueRounding (s R)) (safetyDenominator (s R)) _).andE₂)
  have layers : Γ ⊢[PRAAx] ap2 (sumF (massLayerBody A)) K d ≐ ap2 (sumF (layerBody top)) K x := by
    refine sum_congr_bounded _ _ d x K (.allI (.impI ?_))
    let s (u : PTm n) := Syn.shift u
    let Δ := lt (var 0) (s K) :: Γ.map Fm.shift
    let T : PTm (n+1) := pw two (var 0)
    let Q' := reportHeightDivisions (s R)
    let W' := valueRounding (s R)
    let X := costData (s J) (s j) (s R) (s N) (s r)
    have defn := mass_layer_at (Γ := Δ) A W' (succ (s N)*Q') (pairT Q' X) (var 0)
    have count := threshold_count (Γ := Δ) (s J) (s j) (s R) (s N) (s r) T top
    have e := defn.eqTrans ((congrMul (.eqRefl _) count).eqTrans
      (layer_at (s J) (s j) (s R) (s N) (s r) (var 0) top).eqSymm)
    simpa only [s, Δ, Q, Q', W, W', H, d, x, X, T, A, threshold, layerCost, Syn.shift,
      subst_layerData, subst_valueRounding, subst_reportHeightDivisions, subst_costData,
      subst_pairT, PTm.subst_mul, PTm.subst_succ] using e
  exact le_congr flat (congrAdd (.eqRefl _) layers) (cost_mass_le_dyadic_layers A H W
    (safetyDenominator R) K (pairT Q x) hK cap)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedLeftPoleDyadicLayers
