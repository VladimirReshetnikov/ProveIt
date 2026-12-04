import IPRADerivations.AnalyticNumberTheory.GRH.RetainedRightContourValueTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.RetainedPrimePowerEulerName

/-! The signed canonical Euler samples on the rows of the original right contour. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightContourEulerRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open GaussianRationalMetric (distanceBounded subst_distanceBounded qnegative subst_qnegative)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianCoefficientNameBounds (unit subst_unit)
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
