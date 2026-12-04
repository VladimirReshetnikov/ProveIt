import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorFactor
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Mercator.CountedDiskMercatorSum
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Counting.CountedDiskBlaschkeCount
import IPRADerivations.Foundations.FiniteQueryDemand

/-! # A common Mercator radius for the original two root lists -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition
  (length subst_length append subst_append append_length append_left append_right_at)
open LeanProofs.IPRA.Foundations.FiniteQueryDemand (finiteMaximum finiteMaximum_at)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open CountedDiskBlaschkeCount (rootRadii)
open CountedDiskMercatorFactor
  (selectedSlope selected_radius outsideSlope outsideCut outside_radius outerRadius outerNumerator
    outerDenominator unitDenominator common_radius)
open CountedDiskMercatorSum (slopesBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_selectedSlope' {m : ℕ} (σ : Fin n → PTm m) (a : PTm n) :
    Syn.subst σ (selectedSlope a) = selectedSlope (Syn.subst σ a) := by
  simp [selectedSlope, CountedDiskMercatorFactor.circleRadius, GaussianDominantPairAlgebra.radiusPoint,
    GaussianDominantPairAlgebra.radiusNumerator]

private theorem subst_outsideSlope' {m : ℕ} (σ : Fin n → PTm m) (a : PTm n) :
    Syn.subst σ (outsideSlope a) = outsideSlope (Syn.subst σ a) := by
  simp [outsideSlope, CountedDiskMercatorFactor.circleRadius, GaussianDominantPairAlgebra.radiusPoint,
    GaussianDominantPairAlgebra.radiusNumerator]

private theorem subst_outerRadius' {m : ℕ} (σ : Fin n → PTm m) (a : PTm n) :
    Syn.subst σ (outerRadius a) = outerRadius (Syn.subst σ a) := by
  simp [outerRadius, unitDenominator, outerDenominator]

private theorem subst_outsideCut' {m : ℕ} (σ : Fin n → PTm m) (a : PTm n) :
    Fm.subst (outsideCut a) σ = outsideCut (Syn.subst σ a) := by
  simp [outsideCut]

def selectedBody : PTm 2 := selectedSlope (entry (var 1) (var 0))
def outsideBody : PTm 2 := outsideSlope (entry (var 1) (var 0))
def radiusBody : PTm 2 := outerRadius (entry (var 1) (var 0))

def selectedSlopes (R : PTm n) : PTm n := sequence selectedBody (length R) R
def outsideSlopes (U : PTm n) : PTm n := sequence outsideBody (length U) U
def slopes (R U : PTm n) : PTm n := append (selectedSlopes R) (outsideSlopes U)

ipra_subst selectedSlopes
ipra_subst outsideSlopes
ipra_subst slopes

def denominator (U : PTm n) : PTm n := num 225 + finiteMaximum radiusBody (length U) U

ipra_subst denominator

def outsideRoots (U : PTm n) : Fm PTm n :=
  .all (lt (var 0) (length (Syn.shift U)) ⟶ outsideCut (entry (Syn.shift U) (var 0)))

ipra_subst outsideRoots [subst_outsideCut', Syn.subst_shift, Syn.shift_subst]

theorem slopes_length (R U : PTm n) : Γ ⊢[PRAAx]
    length (slopes R U) ≐ length R+length U :=
  (append_length _ _).eqTrans (congrAdd (sequence_length _ _ _) (sequence_length _ _ _))

theorem selected_slope_at (R U i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length R)) :
    Γ ⊢[PRAAx] entry (slopes R U) i ≐ selectedSlope (entry R i) := by
  have slot := lt_congr (.eqRefl i) (sequence_length (Γ := Γ) selectedBody (length R) R).eqSymm hi
  refine (append_left (b := outsideSlopes U) slot).eqTrans ((sequence_decode selectedBody hi).eqTrans ?_)
  simp only [selectedBody, inst2, subst_selectedSlope', subst_entry, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact .eqRefl _

private theorem outside_index (R U i : PTm n) (hL : Γ ⊢[PRAAx] le (length R) i)
    (hi : Γ ⊢[PRAAx] lt i (length R+length U)) : Γ ⊢[PRAAx] lt (monus i (length R)) (length U) := by
  have e : Γ ⊢[PRAAx] succ i ≐ succ (monus i (length R))+length R :=
    ((congrSucc (eq_add_of_le hL)).eqTrans (succ_add _ _).eqSymm).eqTrans (by ipra_ring)
  exact le_of_add_le_add_right (le_congr e (add_comm _ _) hi)

theorem outside_slope_at (R U i : PTm n) (hL : Γ ⊢[PRAAx] le (length R) i)
    (hi : Γ ⊢[PRAAx] lt i (length R+length U)) :
    Γ ⊢[PRAAx] entry (slopes R U) i ≐ outsideSlope (entry U (monus i (length R))) := by
  let A := selectedSlopes R
  let B := outsideSlopes U
  let j := monus i (length R)
  have ar : Γ ⊢[PRAAx] length A ≐ length R := sequence_length _ _ _
  have br : Γ ⊢[PRAAx] length B ≐ length U := sequence_length _ _ _
  have slot := lt_congr (.eqRefl i) (congrAdd ar br).eqSymm hi
  have left := append_right_at (a := A) (b := B) (le_congr ar.eqSymm (.eqRefl i) hL) slot
  have ro : Γ ⊢[PRAAx] lt j (length U) := outside_index R U i hL hi
  refine left.eqTrans ((LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr (.eqRefl B)
    (congrMonus (.eqRefl i) ar)).eqTrans ((sequence_decode outsideBody ro).eqTrans ?_))
  simp only [outsideBody, inst2, subst_outsideSlope', subst_entry, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact .eqRefl _

theorem denominator_positive (U : PTm n) : Γ ⊢[PRAAx] le one (denominator U) :=
  le_trans (Common.one_le_succ (num 224)) (le_add_right _ _)

private theorem outside_radius_le (U i : PTm n) (hi : Γ ⊢[PRAAx] lt i (length U)) :
    Γ ⊢[PRAAx] le (outerRadius (entry U i)) (denominator U) := by
  have h : Γ ⊢[PRAAx] le (inst2 radiusBody i U) (finiteMaximum radiusBody (length U) U) :=
    finiteMaximum_at radiusBody hi
  have step : Γ ⊢[PRAAx] le (outerRadius (entry U i)) (finiteMaximum radiusBody (length U) U) := by
    simpa only [radiusBody, inst2, subst_outerRadius', subst_entry, Syn.subst_var, Matrix.cons_val_zero,
      Matrix.cons_val_one] using h
  exact le_trans step (le_add_left _ _)

private theorem outside_at (U i : PTm n) (hU : Γ ⊢[PRAAx] outsideRoots U)
    (hi : Γ ⊢[PRAAx] lt i (length U)) : Γ ⊢[PRAAx] outsideCut (entry U i) := by
  have read := hU.allE i
  simp only [Fm.subst_imp, subst_lt, subst_outsideCut', subst_entry, subst_length,
    Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] at read
  exact .impE read hi

/-- The same primitive recursive denominator serves the selected Blaschke
denominators and the normalized factors of the strictly outside roots. -/
theorem slopes_bounded (R U : PTm n) (hR : Γ ⊢[PRAAx] rootRadii R (length R))
    (hU : Γ ⊢[PRAAx] outsideRoots U) : Γ ⊢[PRAAx]
    slopesBounded (slopes R U) (length R+length U) (denominator U) := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift (length R+length U)) :: Γ.map Fm.shift
  let A := Syn.shift R
  let B := Syn.shift U
  let j : PTm (n+1) := var 0
  have hj : Δ ⊢[PRAAx] lt j (length A+length B) := by
    simpa only [A, B, Δ, j, Syn.shift, subst_length, PTm.subst_add] using (Prf.hyp0 : Δ ⊢[PRAAx] _)
  have goal : Δ ⊢[PRAAx] bounded (entry (slopes A B) j) (pred (denominator B)) (denominator B) := by
    refine .orE (lt_or_le j (length A)) ?_ ?_
    · let E := lt j (length A) :: Δ
      have gate : E ⊢[PRAAx] lt j (Syn.shift (length R)) := by
        simpa only [E, A, Syn.shift, subst_length] using (Prf.hyp0 : E ⊢[PRAAx] lt j (length A))
      have root := hR.allOpen.wk.wk.impE gate
      have r := selected_radius (entry A j) root.andE₂
      have gap : (lt j (length A) :: Δ) ⊢[PRAAx] lt (num 196 : PTm (n+1)) (num 225) :=
        le_of_eq_add (d := num 28) (by ipra_ring)
      exact bound_congr (selected_slope_at A B j Prf.hyp0).eqSymm (.eqRefl _) (.eqRefl _)
        (common_radius _ _ _ _ (Common.one_le_succ (num 224)) (le_add_right _ _) gap r)
    · let E := le (length A) j :: Δ
      let i := monus j (length A)
      have hi : E ⊢[PRAAx] lt i (length B) := outside_index A B j Prf.hyp0 hj.wk
      have outside : E ⊢[PRAAx] outsideRoots B := by
        simpa only [E, B, Fm.shift, subst_outsideRoots, Syn.shift] using hU.shift.wk.wk
      have cut := outside_at B i outside hi
      have r := outside_radius (entry B i) cut
      exact bound_congr (outside_slope_at A B j Prf.hyp0 hj.wk).eqSymm (.eqRefl _) (.eqRefl _)
        (common_radius _ (outerNumerator (entry B i)) _ _ r.andE₁ (outside_radius_le B i hi)
          r.andE₂.andE₁ r.andE₂.andE₂)
  simpa only [Δ, A, B, j, Syn.shift, subst_entry, subst_slopes, subst_denominator, PTm.subst_pred]
    using goal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskMercatorSchedule
