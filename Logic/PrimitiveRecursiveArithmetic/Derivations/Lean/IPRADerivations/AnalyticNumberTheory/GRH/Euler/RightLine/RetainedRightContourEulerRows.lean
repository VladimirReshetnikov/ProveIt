import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Right.RetainedRightContourValueTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedPrimePowerEulerName

/-! The signed canonical Euler samples on the rows of the original right contour. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourEulerRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open GaussianRationalMetric (distanceBounded subst_distanceBounded qnegative subst_qnegative)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric distance_triangle_same)
open GaussianNamedDifference (negative_distance)
open GaussianInverseBinomialRows (negative_congr)
open RetainedPrimePowerEulerName (sample sample_at sample_later)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open RetainedRightContourRootSum (rowCount subst_rowCount)
open RetainedRightContourIntegration (quotientSample)
open RetainedRightContourValueTransfer (weightedWindow window_index windowValuesDistance
  window_value_error_dyadic valueClock)
open RetainedTaylorSplitQuotientError (logarithmicDerivative returnedBuffer
  subst_logarithmicDerivative subst_returnedBuffer)
open QuadraticRightBoxGrid (centeredVertex)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Negative canonical prime-power Euler sample at the original ordinate. -/
def signedEulerValue (s q ordinal S H j : PTm n) : PTm n :=
  qnegative (ap2 RetainedPrimePowerEulerName.nameF s (RetainedPrimePowerEulerName.data q ordinal j (S*H) S))

ipra_subst signedEulerValue [RetainedPrimePowerEulerName.subst_data]

private def rowData (s q ordinal S H : PTm n) := pairT s (pairT (pairT q ordinal) (pairT S H))

private def rowBody : PTm 2 :=
  let a := sndT (var 1)
  signedEulerValue (fstT (var 1)) (fstT (fstT a)) (sndT (fstT a))
    (fstT (sndT a)) (sndT (sndT a)) (var 0)

/-- Generate one Euler sample at every full-mesh row at a common precision. -/
def signedEulerRows (s q ordinal S H : PTm n) : PTm n :=
  sequence rowBody (rowCount S H) (rowData s q ordinal S H)

ipra_subst rowData
ipra_subst signedEulerRows [LeanProofs.IPRA.Foundations.MasterCertificate.subst_sequence,
  RetainedRightContourRootSum.subst_rowCount]

theorem signed_euler_row_at (s q ordinal S H j : PTm n) (hj : Γ ⊢[PRAAx] lt j (rowCount S H)) :
    Γ ⊢[PRAAx] entry (signedEulerRows s q ordinal S H) j ≐ signedEulerValue s q ordinal S H j := by
  refine (sequence_decode rowBody hj).eqTrans ?_
  simp only [rowBody,inst2,subst_signedEulerValue,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have hs := fst_pair (Γ := Γ) s (pairT (pairT q ordinal) (pairT S H))
  have ha := snd_pair (Γ := Γ) s (pairT (pairT q ordinal) (pairT S H))
  ipra_congr (signedEulerValue (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) : PTm 6)
    with [hs,ha.fstE.fstE,ha.fstE.sndE,ha.sndE.fstE,ha.sndE.sndE,.eqRefl j] using [rowData]

/-- Weighted canonical Euler observations on the literal selected window. -/
def signedEulerWindow (p s y h q ordinal S H U : PTm n) : PTm n :=
  weightedWindow p y h S H U (signedEulerRows s q ordinal S H)

/-- Pointwise error of the actual split quotient on the full original right mesh. -/
def splitEulerDistance (s q ordinal J k S H r : PTm n) : Fm PTm n :=
  let sh (x : PTm n) := Syn.shift x
  let j : PTm (n+1) := var 0
  .all (lt j (rowCount (sh S) (sh H)) ⟶ distanceBounded
    (logarithmicDerivative (returnedBuffer (sh q) (sh ordinal) (sh J) (sh k))
      (centeredVertex (sh J) (sh S) (sh H) (two*sh S) j))
    (signedEulerValue (sh s) (sh q) (sh ordinal) (sh S) (sh H) j) one (unit (sh r)))

ipra_subst QuadraticRightBoxGrid.centeredVertex [RationalIntegerNormalization.subst_normalize, ZT.subst,
  QuarticTaylorCoefficientProgram.subst_anchor]
ipra_subst splitEulerDistance [Syn.subst_shift,Syn.shift_subst]

private theorem split_euler_at (s q ordinal J k S H r j : PTm n)
    (hd : Γ ⊢[PRAAx] splitEulerDistance s q ordinal J k S H r)
    (hj : Γ ⊢[PRAAx] lt j (rowCount S H)) :
    Γ ⊢[PRAAx] distanceBounded (logarithmicDerivative (returnedBuffer q ordinal J k)
      (centeredVertex J S H (two*S) j)) (signedEulerValue s q ordinal S H j) one (unit r) := by
  have d := hd.allE j
  simp only [Fm.subst_imp,subst_lt,subst_distanceBounded,subst_returnedBuffer,
    subst_logarithmicDerivative,subst_centeredVertex,subst_rowCount,subst_signedEulerValue,subst_unit,
    Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift,PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero] at d
  exact .impE d hj

private theorem signed_sample_later (s t q o S H j : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (GeneratedExponentTables.count q))
    (hS : Γ ⊢[PRAAx] le one S) (hst : Γ ⊢[PRAAx] le s t) :
    Γ ⊢[PRAAx] distanceBounded (signedEulerValue t q o S H j) (signedEulerValue s q o S H j)
      one (unit s) := by
  have read (i : PTm n) : Γ ⊢[PRAAx] signedEulerValue i q o S H j ≐ qnegative (sample i q o j (S*H) S) :=
    negative_congr (sample_at i q o j (S*H) S)
  exact distance_congr (read t).eqSymm (read s).eqSymm (.eqRefl _) (.eqRefl _)
    (negative_distance _ _ _ _ (unit_positive s) (sample_later s t q o j (S*H) S (.andI hq (.andI ho hS)) hst))

/-- Retarget the returned quotient to another literal source observation.
Both observation stages need only be later than the requested row precision. -/
theorem split_euler_distance_retime (r s t q o J k S H : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (GeneratedExponentTables.count q))
    (hS : Γ ⊢[PRAAx] le one S)
    (hs : Γ ⊢[PRAAx] le (succ (succ r)) s) (ht : Γ ⊢[PRAAx] le (succ (succ r)) t)
    (rows : Γ ⊢[PRAAx] splitEulerDistance t q o J k S H (succ (succ r))) :
    Γ ⊢[PRAAx] splitEulerDistance s q o J k S H r := by
  refine .allI (.impI ?_)
  let sh (a : PTm n) := Syn.shift a
  let j : PTm (n+1) := var 0
  let Δ := lt j (rowCount (sh S) (sh H)) :: Γ.map Fm.shift
  let R := succ (succ (sh r))
  have hR : Δ ⊢[PRAAx] le one (unit R) := unit_positive R
  have hsj : Δ ⊢[PRAAx] le R (sh s) := by
    simpa only [R,Δ,sh,Syn.shift,PTm.subst_succ] using (Order.shift_le hs).wk (ψ := lt j _)
  have htj : Δ ⊢[PRAAx] le R (sh t) := by
    simpa only [R,Δ,sh,Syn.shift,PTm.subst_succ] using (Order.shift_le ht).wk (ψ := lt j _)
  have hoj : Δ ⊢[PRAAx] lt (sh o) (GeneratedExponentTables.count (sh q)) := by
    simpa only [Δ,sh,Syn.shift,GeneratedExponentTables.subst_count] using (Order.shift_lt ho).wk (ψ := lt j _)
  have old : Δ ⊢[PRAAx] splitEulerDistance (sh t) (sh q) (sh o) (sh J) (sh k) (sh S) (sh H) R := by
    simpa only [R,Δ,sh,Fm.shift,Syn.shift,subst_splitEulerDistance,PTm.subst_succ] using rows.shift.wk
  have qa := split_euler_at (sh t) (sh q) (sh o) (sh J) (sh k) (sh S) (sh H) R j old Prf.hyp0
  have ta := signed_sample_later R (sh t) (sh q) (sh o) (sh S) (sh H) j
    (Order.shift_one_le hq).wk hoj (Order.shift_one_le hS).wk htj
  have sa := signed_sample_later R (sh s) (sh q) (sh o) (sh S) (sh H) j
    (Order.shift_one_le hq).wk hoj (Order.shift_one_le hS).wk hsj
  have chain := distance_triangle_same _ _ _ _ _ _ hR qa
    (distance_triangle_same _ _ _ _ _ _ hR ta (distance_symmetric _ _ _ _ hR sa))
  have twice : Δ ⊢[PRAAx] unit (succ (sh r)) ≐ unit (sh r)*two := pw_succ two (sh r)
  have fourfold : Δ ⊢[PRAAx] unit R ≐ unit (sh r)*num 4 :=
    (pw_succ two (succ (sh r))).eqTrans
      ((congrMul twice (.eqRefl two)).eqTrans (by ipra_ring))
  exact distance_radius_mono _ _ _ _ one (unit (sh r)) hR (unit_positive (sh r))
    (le_of_eq_add (d := unit (sh r))
      ((one_mul _).eqTrans (fourfold.eqTrans (by ipra_ring)))) chain

/-- The original quotient fold is within one dyadic unit of the literal
weighted canonical Euler fold when the pointwise precision pays `valueClock`. -/
theorem signed_euler_window_error (v r p s y h q ordinal J k S H U : PTm n)
    (hy : Γ ⊢[PRAAx] le one y) (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S)
    (hU : Γ ⊢[PRAAx] le U (S*H)) (hr : Γ ⊢[PRAAx] le (valueClock v y h H) r)
    (hd : Γ ⊢[PRAAx] splitEulerDistance s q ordinal J k S H r) :
    Γ ⊢[PRAAx] distanceBounded (quotientSample p y h q ordinal J k S H U)
      (signedEulerWindow p s y h q ordinal S H U) one (unit v) := by
  refine window_value_error_dyadic v r p y h q ordinal J k S H U (signedEulerRows s q ordinal S H)
    hy hh hS hU hr (.allI (.impI ?_))
  let sh (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let j := monus (sh S*sh H) (sh U)+i
  let Δ := lt i (two*sh U) :: Γ.map Fm.shift
  have hUs : Δ ⊢[PRAAx] le (sh U) (sh S*sh H) := by
    simpa only [sh,Δ,Fm.shift,Syn.shift,subst_le,PTm.subst_mul] using hU.shift.wk
  have hj : Δ ⊢[PRAAx] lt j (rowCount (sh S) (sh H)) := window_index _ _ _ _ hUs Prf.hyp0
  have hds : Δ ⊢[PRAAx] splitEulerDistance (sh s) (sh q) (sh ordinal) (sh J) (sh k) (sh S) (sh H) (sh r) := by
    simpa only [sh,Δ,Fm.shift,Syn.shift,subst_splitEulerDistance] using hd.shift.wk
  have d := split_euler_at (sh s) (sh q) (sh ordinal) (sh J) (sh k) (sh S) (sh H) (sh r) j hds hj
  have e := signed_euler_row_at (sh s) (sh q) (sh ordinal) (sh S) (sh H) j hj
  simpa only [windowValuesDistance,Δ,j,i,sh,Syn.shift,subst_signedEulerRows,subst_unit,one,PTm.subst_succ,PTm.subst_zero] using
    distance_congr (.eqRefl _) e.eqSymm (.eqRefl _) (.eqRefl _) d

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourEulerRows
