import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedExteriorWeightedRows
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedPoleBox

/-! # Nearest-corner clearance of the literal exterior weighted column -/

set_option autoImplicit false
set_option maxHeartbeats 695000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedExteriorWeightedMesh

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalHorner (qzero positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalL1 (rawDen raw_den_positive)
open RetainedHorizontalContourGeometry (rowCount)
open RetainedPoleMeshTranslation (Rotation)
open RetainedPoleBox (cornerGap horizontal_guard vertical_guard)
open RetainedPoleStripGeometry (cap exterior_of_mask exterior_left_gap exterior_right_gap exterior_bottom_gap exterior_top_gap)
open RetainedRectangleRootSelection (crossingBit)
open RetainedExteriorWeightedCells (Inputs)
open RetainedExteriorWeightedRows (exterior_original_tolerance)
open RetainedWeightedColumnTolerance (mesh precision)
open RetainedRegularContourColumns (weightedColumn)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem Inputs.weaken {Δ : List (Fm PTm n)} {p K B H y h t r L U : PTm n}
    (f : Inputs Γ p K B H y h t r L U) (embed : ∀ {A : Fm PTm n}, (Γ ⊢[PRAAx] A) → (Δ ⊢[PRAAx] A)) :
    Inputs Δ p K B H y h t r L U :=
  ⟨embed f.hy,embed f.hh,embed f.hB,embed f.ht,embed f.hL,embed f.hlo,embed f.hU,embed f.clock⟩

private theorem nearest_corner_tolerance (o : Rotation) (p K B H C Q y h J S₀ L₀ U₀ F R i Hg V : PTm n)
    (hS₀ : Γ ⊢[PRAAx] le one S₀)
    (hcap : Γ ⊢[PRAAx] le (cap J S₀ U₀ (entry R i)) C)
    (hden : Γ ⊢[PRAAx] le (S₀*rawDen (entry R i)) Q)
    (hV : Γ ⊢[PRAAx] le one V)
    (hp : Γ ⊢[PRAAx] le (precision Q y h H V) p) :
    let r := entry R i
    let t := F*S₀
    let S := t*rawDen r
    let L := F*(L₀*rawDen r)
    let U := F*(U₀*rawDen r)
    (Inputs Γ p K B H y h t r L U) →
    (Γ ⊢[PRAAx] le U (S*Hg)) →
    (Γ ⊢[PRAAx] le (mesh o p B H C Q J r y h V) S) →
    (Γ ⊢[PRAAx] cornerGap o J S₀ U₀ r F L zero (rowCount S L) (two*U)) →
    (Γ ⊢[PRAAx] distanceBounded (weightedColumn K y h J S L U Hg R i) qzero one V) := by
  intro r t S L U f hW hm hg
  let W := rowCount S L
  let T := two*U
  have hQ : Γ ⊢[PRAAx] le one Q := le_trans (positive_product _ _ hS₀ (raw_den_positive r)) hden
  have right : Γ ⊢[PRAAx] (L+W) ≐ two*S := (eq_add_of_le f.hL).eqSymm
  have capX : Γ ⊢[PRAAx] le (L+W) (two*(F*(S₀*rawDen r))) :=
    le_congr right.eqSymm (by dsimp [S,t]; ipra_ring) (le_refl (two*S))
  have capY : Γ ⊢[PRAAx] le (zero+T) (two*(F*(U₀*rawDen r))) :=
    le_congr (zero_add T).eqSymm (.eqRefl _) (le_refl T)
  have bot := horizontal_guard o C Q J S₀ U₀ r F L zero W T zero hS₀ hcap hden capX capY hg (le_refl zero) (zero_le _)
  have top := horizontal_guard o C Q J S₀ U₀ r F L zero W T T hS₀ hcap hden capX capY hg (zero_le _)
    (le_congr (.eqRefl _) (zero_add T).eqSymm (le_refl T))
  have left := vertical_guard o C Q J S₀ U₀ r F L zero W T L hS₀ hcap hden capX capY hg (le_refl L) (le_add_right _ _)
  have right' := vertical_guard o C Q J S₀ U₀ r F L zero W T (two*S) hS₀ hcap hden capX capY hg
    (le_trans (le_add_right L W) (le_congr (.eqRefl _) right (le_refl (L+W))))
    (le_congr (.eqRefl _) right.eqSymm (le_refl _))
  exact exterior_original_tolerance o p K B H C Q y h J t R i L U Hg V f hQ hW hV hp hm bot top left right'

/-- One precomputed mesh allowance pays all directional exterior cases. -/
def meshReserve (p B H C Q J r y h V : PTm n) : PTm n :=
  (mesh .identity p B H C Q J r y h V+mesh .halfTurn p B H C Q J r y h V)+
    (mesh .clockwise p B H C Q J r y h V+mesh .counterclockwise p B H C Q J r y h V)

theorem mesh_paid (o : Rotation) (p B H C Q J r y h V : PTm n) :
    Γ ⊢[PRAAx] le (mesh o p B H C Q J r y h V) (meshReserve p B H C Q J r y h V) := by
  cases o
  · exact le_trans (le_add_right _ _) (le_add_right _ _)
  · exact le_trans (le_add_left _ _) (le_add_right _ _)
  · exact le_trans (le_add_right _ _) (le_add_left _ _)
  · exact le_trans (le_add_left _ _) (le_add_left _ _)

/-- The literal crossing miss and coarse rectangle determine the four
original edge clearances. The polynomial coefficients and their reserve
are fixed before the refinement F and final sample clock K are chosen. -/
theorem excluded_column_tolerance (p K B H C Q y h J S₀ L₀ U₀ F R i Hg V : PTm n)
    (hS₀ : Γ ⊢[PRAAx] le one S₀)
    (hcap : Γ ⊢[PRAAx] le (cap J S₀ U₀ (entry R i)) C)
    (hden : Γ ⊢[PRAAx] le (S₀*rawDen (entry R i)) Q)
    (hV : Γ ⊢[PRAAx] le one V)
    (hp : Γ ⊢[PRAAx] le (precision Q y h H V) p)
    (miss : Γ ⊢[PRAAx] crossingBit J S₀ L₀ U₀ (entry R i) ≐ zero) :
    let r := entry R i
    let t := F*S₀
    let S := t*rawDen r
    let L := F*(L₀*rawDen r)
    let U := F*(U₀*rawDen r)
    (Inputs Γ p K B H y h t r L U) →
    (Γ ⊢[PRAAx] le U (S*Hg)) →
    (Γ ⊢[PRAAx] le (meshReserve p B H C Q J r y h V) S) →
    (Γ ⊢[PRAAx] distanceBounded (weightedColumn K y h J S L U Hg R i) qzero one V) := by
  intro r t S L U f hW hm
  let W := rowCount S L
  let T := two*U
  let result := distanceBounded (weightedColumn K y h J S L U Hg R i) qzero one V
  have right : Γ ⊢[PRAAx] (L+W) ≐ two*S := (eq_add_of_le f.hL).eqSymm
  have capX : Γ ⊢[PRAAx] le (L+W) (two*(F*(S₀*rawDen r))) :=
    le_congr right.eqSymm (by dsimp [S,t]; ipra_ring) (le_refl (two*S))
  have capY : Γ ⊢[PRAAx] le (zero+T) (two*(F*(U₀*rawDen r))) :=
    le_congr (zero_add T).eqSymm (.eqRefl _) (le_refl T)
  have applyCorner {Δ : List (Fm PTm n)} (embed : ∀ {A : Fm PTm n}, (Γ ⊢[PRAAx] A) → (Δ ⊢[PRAAx] A))
      (o : Rotation) (g : Δ ⊢[PRAAx] cornerGap o J S₀ U₀ r F L zero W T) : Δ ⊢[PRAAx] result :=
    nearest_corner_tolerance o p K B H C Q y h J S₀ L₀ U₀ F R i Hg V (embed hS₀) (embed hcap) (embed hden)
      (embed hV) (embed hp) (Inputs.weaken f embed) (embed hW) (le_trans (mesh_paid o _ _ _ _ _ _ _ _ _ _) (embed hm)) g
  refine .orE (exterior_of_mask J S₀ L₀ U₀ r miss) ?_ ?_
  · exact applyCorner (fun a => a.wk) .identity (exterior_left_gap J S₀ L₀ U₀ r F L zero Prf.hyp0 (le_refl L))
  refine .orE Prf.hyp0 ?_ ?_
  · exact applyCorner (fun a => a.wk.wk) .halfTurn
      (exterior_right_gap J S₀ U₀ r F (L+W) zero hS₀.wk.wk Prf.hyp0 capX.wk.wk)
  refine .orE Prf.hyp0 ?_ ?_
  · exact applyCorner (fun a => a.wk.wk.wk) .clockwise (exterior_bottom_gap J S₀ U₀ r F L zero Prf.hyp0)
  · exact applyCorner (fun a => a.wk.wk.wk) .counterclockwise
      (exterior_top_gap J S₀ U₀ r F L (zero+T) Prf.hyp0 capY.wk.wk.wk)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedExteriorWeightedMesh
