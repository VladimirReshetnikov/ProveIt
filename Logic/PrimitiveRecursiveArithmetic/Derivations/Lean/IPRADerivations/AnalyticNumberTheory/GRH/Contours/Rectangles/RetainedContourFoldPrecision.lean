import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourRootSum
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement

/-! # Object precision transfer for the literal retained root fold -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedContourFoldPrecision

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalMetric (qsub bounded distanceBounded subst_bounded subst_distanceBounded)
open GaussianRationalReciprocal (reciprocal subst_reciprocal)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRiemannRefinement (termsDistance sum_distance)
open GaussianRationalFubini (column columnBody column_entry columnSumBody column_sum_at columnFirst)
open RetainedRightContourRootSum (rootCell foldData subst_foldData cell_at perRootFold)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Distances of the original weights on one fixed query list. -/
def weightDistances (W' W M C D : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶ distanceBounded (entry (Syn.shift W') (var 0))
    (entry (Syn.shift W) (var 0)) (Syn.shift C) (Syn.shift D))

/-- Norm estimates for the fixed reciprocal in one root column. -/
def columnBounds (R V M i B A : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift M) ⟶
    bounded (reciprocal (qsub (entry (Syn.shift V) (var 0)) (entry (Syn.shift R) (Syn.shift i))))
      (Syn.shift B) (Syn.shift A))

/-- The analogous bounds for every retained occurrence index. -/
def factorBounds (R V M B A : PTm n) : Fm PTm n :=
  .all (lt (var 0) (length (Syn.shift R)) ⟶
    columnBounds (Syn.shift R) (Syn.shift V) (Syn.shift M) (var 0) (Syn.shift B) (Syn.shift A))

ipra_subst weightDistances [Syn.subst_shift,Syn.shift_subst]
ipra_subst columnBounds [Syn.subst_shift,Syn.shift_subst]
ipra_subst factorBounds [Syn.subst_shift,Syn.shift_subst]

private theorem column_distance (R V W' W M i B A C D : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hD : Γ ⊢[PRAAx] le one D)
    (hw : Γ ⊢[PRAAx] weightDistances W' W M C D)
    (hcols : Γ ⊢[PRAAx] columnBounds R V M i B A) :
    Γ ⊢[PRAAx] distanceBounded (column rootCell i M (foldData R V W')) (column rootCell i M (foldData R V W))
      (M*(B*C)) (A*D) := by
  have rows : Γ ⊢[PRAAx] termsDistance (columnBody rootCell) (columnBody rootCell) M
      (pairT i (foldData R V W')) (pairT i (foldData R V W)) (B*C) (A*D) := by
    refine .allI (.impI ?_)
    let s (x : PTm n) := Syn.shift x
    let j : PTm (n+1) := var 0
    let Δ := lt j (s M) :: Γ.map Fm.shift
    let w' := entry (s W') j
    let w := entry (s W) j
    let recip := reciprocal (qsub (entry (s V) j) (entry (s R) (s i)))
    have row : Δ ⊢[PRAAx] distanceBounded w' w (s C) (s D) := .impE hw.allOpen.wk Prf.hyp0
    have rb : Δ ⊢[PRAAx] bounded recip (s B) (s A) := .impE hcols.allOpen.wk Prf.hyp0
    have mul := distance_mul_left (Order.shift_one_le hA).wk (Order.shift_one_le hD).wk rb row
    have cell (W₀ : PTm n) : Δ ⊢[PRAAx] qmul recip (entry (s W₀) j) ≐
        inst2 (columnBody rootCell) j (pairT (s i) (foldData (s R) (s V) (s W₀))) :=
      (qmul_commutative _ _).eqTrans ((cell_at (s R) (s V) (s W₀) j (s i)).eqSymm.eqTrans
        (column_entry rootCell j (s i) (foldData (s R) (s V) (s W₀))).eqSymm)
    simpa only [s,j,Δ,Syn.shift,subst_foldData,subst_pairT,PTm.subst_mul] using
      distance_congr (cell W') (cell W) (.eqRefl _) (.eqRefl _) mul
  exact sum_distance _ _ M _ _ _ _ (positive_product _ _ hA hD) rows

/-- Sum the errors of the actual root and query cells. The query list
and every selected reciprocal stay fixed while the weights change. -/
theorem per_root_precision (R V W' W M B A C D : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hD : Γ ⊢[PRAAx] le one D)
    (hw : Γ ⊢[PRAAx] weightDistances W' W M C D)
    (hf : Γ ⊢[PRAAx] factorBounds R V M B A) :
    Γ ⊢[PRAAx] distanceBounded (perRootFold R V W' M) (perRootFold R V W M)
      (length R*(M*(B*C))) (A*D) := by
  have cols : Γ ⊢[PRAAx] termsDistance (columnSumBody rootCell) (columnSumBody rootCell) (length R)
      (pairT M (foldData R V W')) (pairT M (foldData R V W)) (M*(B*C)) (A*D) := by
    refine .allI (.impI ?_)
    let s (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let Δ := lt i (length (s R)) :: Γ.map Fm.shift
    have wb : Δ ⊢[PRAAx] weightDistances (s W') (s W) (s M) (s C) (s D) := by
      simpa only [Δ,s,Syn.shift,Fm.shift,subst_weightDistances] using hw.shift.wk
    have bounds : Δ ⊢[PRAAx] columnBounds (s R) (s V) (s M) i (s B) (s A) :=
      .impE hf.allOpen.wk Prf.hyp0
    have diff := column_distance (s R) (s V) (s W') (s W) (s M) i (s B) (s A) (s C) (s D)
      (Order.shift_one_le hA).wk (Order.shift_one_le hD).wk wb bounds
    simpa only [s,i,Δ,Syn.shift,subst_length,subst_foldData,subst_pairT,PTm.subst_mul] using
      distance_congr (column_sum_at rootCell i (s M) (foldData (s R) (s V) (s W'))).eqSymm
        (column_sum_at rootCell i (s M) (foldData (s R) (s V) (s W))).eqSymm
        (.eqRefl _) (.eqRefl _) diff
  exact sum_distance _ _ _ _ _ _ _ (positive_product _ _ hA hD) cols

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedContourFoldPrecision
