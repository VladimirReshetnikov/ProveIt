import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedEulerOrdinateRecoding
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightShortCutoffAlignment

/-! The exact original right-edge Dirichlet observation is invariant
under proportional refinement of its real and ordinate coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightRawOrdinateRecoding

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (positive_product)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum_index_congr)
open ChangedLevelPrimePrefix (prefixData subst_prefixData source_row)
open RawCharacterPrunedSampling (shortCutoff)
open RawCharacterPrecision (cutoffClock)
open RawCharacterWeightPrecision (weightClock)
open RetainedCharacterDyadicCycle (cycleSamplePrecision)
open RetainedEulerOrdinateRecoding (weighted_phase_scaled)
open RetainedEulerRectangularComparison (dirichletHead)
open RetainedRightShortCutoffAlignment (short_prefix_as_dirichlet_head)
open RetainedRightStridedPrefixDifference (rawVertex prefixVertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The normalized finite Dirichlet head keeps the same exact
samples under proportional ordinate recoding. -/
theorem dirichlet_head_scaled (X q ordinal c K p tpos tneg D m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hD : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] dirichletHead q ordinal c K p tpos tneg D X ≐
      dirichletHead q ordinal c K p (tpos*m) (tneg*m) (D*m) X := by
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
  simp only [Syn.shift,subst_prefixData,LeanProofs.IPRA.PTm.subst_mul,two,one,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh X) :: Γ.map Fm.shift
  have qp : Δ ⊢[PRAAx] sh q ≐ succ (pred (sh q)) :=
    Common.pos_of_one_le (Order.shift_one_le hq).wk
  have first := source_row (sh q) (sh ordinal) (sh c) (sh K) (sh p) two one
    (sh tpos) (sh tneg) (sh D) i qp
  have last := source_row (sh q) (sh ordinal) (sh c) (sh K) (sh p) two one
    (sh tpos*sh m) (sh tneg*sh m) (sh D*sh m) i qp
  have phase := weighted_phase_scaled (Γ := Δ) (sh K) (sh p) two one (sh tpos) (sh tneg)
    (sh D) (sh m) (succ i) (Order.shift_one_le hD).wk (Order.shift_one_le hm).wk
  exact first.eqTrans ((qmul_congr (.eqRefl _) phase).eqTrans last.eqSymm)

private theorem dirichlet_head_negative_congr (X q ordinal c K p tpos D : PTm n)
    {a b : PTm n} (e : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] dirichletHead q ordinal c K p tpos a D X ≐ dirichletHead q ordinal c K p tpos b D X := by
  have packed : Γ ⊢[PRAAx] prefixData q ordinal c K p two one tpos a D ≐
      prefixData q ordinal c K p two one tpos b D := by
    ipra_congr (prefixData (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7)
      (var 8) (var 9) : PTm 10)
      with [.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,e,.eqRefl _]
      using [subst_prefixData]
  exact sum_index_congr CorrectedCharacterWeightedTail.body (.eqRefl X) packed

theorem right_prefix_scaled (X q ordinal c K p S H j m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] prefixVertex X q ordinal c K p S H j ≐
      prefixVertex X q ordinal c K p (S*m) H (j*m) := by
  have first := short_prefix_as_dirichlet_head X q ordinal c K p S H j hq hS
  have scaled := dirichlet_head_scaled X q ordinal c K p j (S*H) S m hq hS hm
  have eq : Γ ⊢[PRAAx] (S*H)*m ≐ (S*m)*H := by ipra_ring
  have reindex := dirichlet_head_negative_congr X q ordinal c K p (j*m) (S*m) eq
  have last := short_prefix_as_dirichlet_head X q ordinal c K p (S*m) H (j*m) hq
    (positive_product _ _ hS hm)
  exact first.eqTrans (scaled.eqTrans (reindex.eqTrans last.eqSymm))

/-- The actual raw strided name at a corresponding original right
vertex has exactly the same code on the refined mesh. -/
theorem raw_vertex_scaled (u q ordinal S H j m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hS : Γ ⊢[PRAAx] le one S) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] rawVertex u q ordinal S H j ≐ rawVertex u q ordinal (S*m) H (j*m) := by
  let T := num 16*RawCharacterStridedName.stage u q H (num 16)
  let X := shortCutoff q T
  let p := cutoffClock q T
  let c := cycleSamplePrecision q p
  let K := weightClock q T
  have first := RawCharacterStridedName.sample_at (Γ := Γ) u q ordinal (two*S) S j (S*H) S H (num 16)
  have last := RawCharacterStridedName.sample_at (Γ := Γ) u q ordinal (two*(S*m)) (S*m)
    (j*m) ((S*m)*H) (S*m) H (num 16)
  exact first.eqTrans ((right_prefix_scaled X q ordinal c K p S H j m hq hS hm).eqTrans last.eqSymm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightRawOrdinateRecoding
