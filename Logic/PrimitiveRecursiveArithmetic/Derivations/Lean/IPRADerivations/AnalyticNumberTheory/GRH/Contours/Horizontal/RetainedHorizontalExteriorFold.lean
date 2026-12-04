import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalReturnedCost
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalDiskOutsidePolynomial

/-! Read the actual exterior fold as a weighted sum of signed pole rows. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalExteriorFold

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalReciprocal (reciprocal)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalNaturalScale (natScale subst_natScale natScale_congr naturalPoint natScale_as_product
  natScale_product)
open GaussianRationalFiniteSum (sum subst_sum multiply_body_at sum_multiply)
open GaussianRationalFubini (rowBody columnBody rowSumBody columnSumBody row_entry column_entry
  row_sum_at column_sum_at rowFirst columnFirst)
open RetainedHorizontalCostDiskMask (diskBit subst_diskBit)
open RetainedHorizontalCostFold (diskData countBody count_body_at subst_diskData)
open RetainedHorizontalReturnedCost (exteriorFold outside_at subst_maskData)
open RetainedHorizontalDiskOutsidePolynomial (omittedPhysicalPoleSum subst_omittedPhysicalPoleSum
  omitted_physical_pole_at)
open RetainedRightContourRootSum (rootCell foldData subst_foldData cell_at rootContribution)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def gridData (J R a V B : PTm n) : PTm n :=
  pairT (diskData J R a) (foldData R V B)

ipra_subst gridData [subst_diskData,subst_foldData]

private def gridBody (top : Bool) : PTm 3 :=
  natScale (monus one (inst2 (countBody top) (var 1) (fstT (var 2))))
    (inst3 rootCell (var 0) (var 1) (sndT (var 2)))

private theorem grid_at (J R a V B j i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst3 (gridBody top) j i (gridData J R a V B) ≐
      natScale (monus one (diskBit J R a (entry R i) top)) (inst3 rootCell j i (foldData R V B)) := by
  change Γ ⊢[PRAAx] Syn.subst ![j,i,gridData J R a V B]
    (natScale (monus one (inst2 (countBody top) (var 1) (fstT (var 2))))
      (inst3 rootCell (var 0) (var 1) (sndT (var 2)))) ≐ _
  simp only [subst_natScale,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,
    subst_inst2,subst_inst3,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two]
  exact natScale_congr
    (congrMonus (.eqRefl _) ((congrInst2 (countBody top) (.eqRefl _) (fst_pair _ _)).eqTrans
      (count_body_at J R a i top)))
    (congrInst3 rootCell (.eqRefl _) (.eqRefl _) (snd_pair _ _))

private theorem grid_column (J R a V B M i : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (columnSumBody (gridBody top)) i (pairT M (gridData J R a V B)) ≐
      natScale (monus one (diskBit J R a (entry R i) top)) (rootContribution R V B M i) := by
  let X := gridData J R a V B
  let Z := foldData R V B
  let f := columnBody rootCell
  let c := monus one (diskBit J R a (entry R i) top)
  let t := naturalPoint c
  refine (column_sum_at (gridBody top) i M X).eqTrans ?_
  change Γ ⊢[PRAAx] sum (columnBody (gridBody top)) M (pairT i X) ≐ natScale c (sum f M (pairT i Z))
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))).eqTrans
    ((sum_multiply f t M (pairT i Z)).eqTrans (natScale_as_product c _).eqSymm)
  let sh (u : PTm n) := Syn.shift u
  let j : PTm (n+1) := var 0
  let Δ := lt j (sh M) :: Γ.map Fm.shift
  let mask := monus one (diskBit (sh J) (sh R) (sh a) (entry (sh R) (sh i)) top)
  let Z' := foldData (sh R) (sh V) (sh B)
  let X' := gridData (sh J) (sh R) (sh a) (sh V) (sh B)
  have h := (column_entry (Γ := Δ) (gridBody top) j (sh i) X').eqTrans
    ((grid_at (sh J) (sh R) (sh a) (sh V) (sh B) j (sh i) top).eqTrans
      ((natScale_as_product mask _).eqTrans
        (qmul_congr (.eqRefl _) (column_entry rootCell j (sh i) Z').eqSymm)))
  have eq := multiply_body_at (Γ := Δ) f (naturalPoint mask) j (pairT (sh i) Z')
  simpa only [X,Z,t,c,f,X',Z',mask,Δ,sh,Syn.shift,subst_pairT,subst_gridData,subst_foldData,
    subst_diskBit,subst_entry,PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,
    GaussianRationalNaturalScale.subst_naturalPoint] using h.eqTrans eq.eqSymm

private theorem grid_row (J R a V B j : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (rowSumBody (gridBody top)) j (pairT (length R) (gridData J R a V B)) ≐
      qmul (entry B j) (omittedPhysicalPoleSum J R a (entry V j) top) := by
  let X := gridData J R a V B
  let t := entry B j
  refine (row_sum_at (gridBody top) j (length R) X).eqTrans ?_
  unfold omittedPhysicalPoleSum GaussianRationalBlockSums.maskedPrefix
  change Γ ⊢[PRAAx] sum (rowBody (gridBody top)) (length R) (pairT j X) ≐ qmul t (sum _ _ _)
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))).eqTrans
    (sum_multiply _ t _ _)
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh (length R)) :: Γ.map Fm.shift
  let mask := monus one (diskBit (sh J) (sh R) (sh a) (entry (sh R) i) top)
  let w := entry (sh B) (sh j)
  let p := reciprocal (GaussianRationalMetric.qsub (entry (sh V) (sh j)) (entry (sh R) i))
  let X' := gridData (sh J) (sh R) (sh a) (sh V) (sh B)
  have cell : Δ ⊢[PRAAx] inst2 (rowBody (gridBody top)) i (pairT (sh j) X') ≐ qmul w (natScale mask p) :=
    (row_entry (Γ := Δ) (gridBody top) (sh j) i X').eqTrans
      ((grid_at (sh J) (sh R) (sh a) (sh V) (sh B) (sh j) i top).eqTrans
        ((natScale_congr (.eqRefl _) (cell_at (sh R) (sh V) (sh B) (sh j) i)).eqTrans
          (natScale_product mask w p).eqSymm))
  have read := omitted_physical_pole_at (Γ := Δ) (sh J) (sh R) (sh a) (entry (sh V) (sh j)) i top
  have use {f : PTm 2} {x u : PTm (n+1)} (h : Δ ⊢[PRAAx] inst2 f i x ≐ u) :
      Δ ⊢[PRAAx] inst2 (GaussianRationalFiniteSum.multiplyBody f) i (pairT w x) ≐ qmul w u :=
    (multiply_body_at f w i x).eqTrans (qmul_congr (.eqRefl _) h)
  have mult := use read
  simpa only [X,X',t,w,Δ,sh,Syn.shift,subst_pairT,subst_gridData,subst_diskData,subst_entry,
    RetainedHorizontalDiskOutsidePolynomial.subst_chartPoleData] using
    cell.eqTrans mult.eqSymm

private def exteriorRowData (J R a V B : PTm n) : PTm n :=
  pairT (diskData J R a) (pairT V B)

ipra_subst exteriorRowData [subst_diskData]

private def exteriorRowBody (top : Bool) : PTm 2 :=
  let d := fstT (var 1)
  let p := fstT d
  let w := sndT (var 1)
  qmul (entry (sndT w) (var 0))
    (omittedPhysicalPoleSum (fstT p) (sndT p) (sndT d) (entry (fstT w) (var 0)) top)

private theorem exterior_row_at (J R a V B j : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] inst2 (exteriorRowBody top) j (exteriorRowData J R a V B) ≐
      qmul (entry B j) (omittedPhysicalPoleSum J R a (entry V j) top) := by
  simp only [inst2,exteriorRowBody,subst_qmul,subst_omittedPhysicalPoleSum,subst_entry,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have h := fst_pair (Γ := Γ) (diskData J R a) (pairT V B)
  have w := snd_pair (Γ := Γ) (diskData J R a) (pairT V B)
  ipra_congr (qmul (entry (var 0) (var 1))
    (omittedPhysicalPoleSum (var 2) (var 3) (var 4) (entry (var 5) (var 1)) top) : PTm 6)
    with [w.sndE,.eqRefl j,h.fstE.fstE,h.fstE.sndE,h.sndE,w.fstE]
    using [exteriorRowData,diskData,subst_omittedPhysicalPoleSum]

/-- The literal complementary returned-root fold equals the weighted
signed pole row sum over the same original query and weight tables. -/
theorem exterior_fold_as_rows (J R a V B M : PTm n) (top : Bool) :
    Γ ⊢[PRAAx] exteriorFold J R a V B M top ≐
      sum (exteriorRowBody top) M (exteriorRowData J R a V B) := by
  let X := gridData J R a V B
  have col : Γ ⊢[PRAAx] exteriorFold J R a V B M top ≐ columnFirst (gridBody top) M (length R) X := by
    unfold exteriorFold columnFirst
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let sh (u : PTm n) := Syn.shift u
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh (length R)) :: Γ.map Fm.shift
    let f := columnSumBody rootCell
    let Z := foldData (sh R) (sh V) (sh B)
    have read := (outside_at (Γ := Δ) f (sh J) (sh R) (sh a) (pairT (sh M) Z) i top).eqTrans
      (natScale_congr (.eqRefl _) (column_sum_at rootCell i (sh M) Z))
    simpa only [X,Z,f,Δ,sh,Syn.shift,subst_pairT,subst_maskData,subst_foldData,subst_gridData,
      rootContribution] using
      read.eqTrans (grid_column (sh J) (sh R) (sh a) (sh V) (sh B) (sh M) i top).eqSymm
  have row : Γ ⊢[PRAAx] rowFirst (gridBody top) M (length R) X ≐
      sum (exteriorRowBody top) M (exteriorRowData J R a V B) := by
    unfold rowFirst
    refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ (.allI (.impI ?_))
    let sh (u : PTm n) := Syn.shift u
    let j : PTm (n+1) := var 0
    let Δ := lt j (sh M) :: Γ.map Fm.shift
    simpa only [X,Δ,sh,Syn.shift,subst_pairT,subst_length,subst_gridData,subst_exteriorRowData] using
      (grid_row (Γ := Δ) (sh J) (sh R) (sh a) (sh V) (sh B) j top).eqTrans
        (exterior_row_at (sh J) (sh R) (sh a) (sh V) (sh B) j top).eqSymm
  exact col.eqTrans ((GaussianRationalFubini.fubini (gridBody top) M (length R) X).eqSymm.eqTrans row)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedHorizontalExteriorFold
