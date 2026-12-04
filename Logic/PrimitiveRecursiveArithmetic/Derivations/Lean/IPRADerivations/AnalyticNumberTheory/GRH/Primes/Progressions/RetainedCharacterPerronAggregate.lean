import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterHarmonicCutoffReadback
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameArithmetic

/-! The complete original nonprincipal Perron averages, together with
the one principal row, approximate the literal harmonic progression. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronAggregate

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianRationalHorner (qadd subst_qadd positive_product)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRiemannRefinement (sum_distance)
open GaussianRationalFiniteSum (sum subst_sum)
open GaussianRationalFubini (columnSumBody columnFirst)
open GaussianNameArithmetic (sum_difference_cancel_right)
open GaussianReconstructionRoots (distance_triangle)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRootSchedule (binaryLength subst_binaryLength)
open GeneratedExponentTables (count subst_count)
open PrimePowerCutoffTable (retainedCount cutoffTable shift_retainedCount shift_cutoffTable)
open ComparatorHarmonicProgressions (harmonicWeight)
open RetainedCharacterHarmonicSum (weightedData subst_weightedData)
open RetainedCharacterHarmonicFubini (matrixBody characterFirst character_first_against_progression)
open RetainedCharacterColumnCancellation (columnPrecision)
open RetainedCharacterHarmonicCutoffReadback (sampled_average_against_character_row)
open RetainedComparatorHarmonicCutoff (rowErrorNumerator rowErrorDenominator subst_rowErrorNumerator
  subst_rowErrorDenominator row_error_denominator_positive)
open RetainedRightPerronSmoothedAverage (sampledAverage)
open RetainedPrimePowerEulerName (clock subst_clock charClock subst_charClock)
open RetainedPrimePowerCoefficients (coefficientData subst_coefficientData coefficientBody)
open RetainedPrimeAverageUnsmoothing (smoothed cutoff windowData subst_windowData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_sampledAverage {k : ℕ} (σ : Fin n → PTm k) (s y h q o : PTm n) :
    Syn.subst σ (sampledAverage s y h q o) = sampledAverage (Syn.subst σ s) (Syn.subst σ y) (Syn.subst σ h)
      (Syn.subst σ q) (Syn.subst σ o) := by
  change Syn.subst σ (smoothed coefficientBody y h (coefficientData q o (charClock s) (clock s))) =
    smoothed coefficientBody (Syn.subst σ y) (Syn.subst σ h)
      (coefficientData (Syn.subst σ q) (Syn.subst σ o) (charClock (Syn.subst σ s)) (clock (Syn.subst σ s)))
  simp only [smoothed,cutoff,subst_qadd,subst_sum,subst_windowData,subst_coefficientData,subst_charClock,subst_clock,PTm.subst_succ]

private def averageData (s y h q : PTm n) : PTm n := pairT (pairT s y) (pairT h q)

ipra_subst averageData [subst_pairT]

private def averageBody : PTm 2 :=
  let x := var 1
  let l := fstT x
  let r := sndT x
  sampledAverage (fstT l) (sndT l) (fstT r) (sndT r) (var 0)

private theorem average_body_at (s y h q o : PTm n) :
    Γ ⊢[PRAAx] inst2 averageBody o (averageData s y h q) ≐ sampledAverage s y h q o := by
  let x := averageData s y h q
  have l : Γ ⊢[PRAAx] fstT x ≐ pairT s y := fst_pair _ _
  have r : Γ ⊢[PRAAx] sndT x ≐ pairT h q := snd_pair _ _
  simp only [averageBody,inst2,subst_sampledAverage,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (sampledAverage (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [(congrFst l).eqTrans (fst_pair _ _),(congrSnd l).eqTrans (snd_pair _ _),
      (congrFst r).eqTrans (fst_pair _ _),(congrSnd r).eqTrans (snd_pair _ _),.eqRefl o]
    using [subst_sampledAverage]

/-- Literal sum of the original sampled nonprincipal averages. -/
def nonprincipalAverageSum (s y h q : PTm n) : PTm n :=
  sum averageBody (count q) (averageData s y h q)

/-- The principal row already included once in the exact comparator matrix. -/
def principalRow (s y q X D : PTm n) : PTm n :=
  inst2 (columnSumBody matrixBody) (count q) (pairT (retainedCount y)
    (weightedData q (charClock s) (harmonicDyadicMesh X D) (harmonicDyadicHorizon X D) (cutoffTable y)))

def rowBudget (s y h X D : PTm n) : PTm n :=
  (h*(num 65*binaryLength (y+h)))*rowErrorDenominator (clock s) X D+
    (succ y*rowErrorNumerator (clock s) X D)*num 64

ipra_subst rowBudget [subst_binaryLength,subst_rowErrorDenominator,subst_rowErrorNumerator,subst_clock]

private theorem harmonic_mesh_shift (X D : PTm n) :
    Syn.shift (harmonicDyadicMesh X D) = harmonicDyadicMesh (Syn.shift X) (Syn.shift D) := by
  simp only [harmonicDyadicMesh,Syn.shift,pw,blog,subst_ap1,subst_ap2,PTm.subst_num,PTm.subst_add,PTm.subst_mul,PTm.subst_succ]

private theorem harmonic_horizon_shift (X D : PTm n) :
    Syn.shift (harmonicDyadicHorizon X D) = harmonicDyadicHorizon (Syn.shift X) (Syn.shift D) := by
  simp only [harmonicDyadicHorizon,harmonicDyadicMesh,Syn.shift,pw,blog,subst_ap1,subst_ap2,PTm.subst_num,
    PTm.subst_add,PTm.subst_mul,PTm.subst_succ]

/-- Sum the original right-edge error over the actual retained ordinals
and add the same original principal entry to both sides. -/
theorem average_sum_against_character_first (s y h q X D : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hh : Γ ⊢[PRAAx] le one h)
    (hX : Γ ⊢[PRAAx] le one X) (hD : Γ ⊢[PRAAx] le one D) (hy : Γ ⊢[PRAAx] le y X) :
    let M := harmonicDyadicMesh X D
    let L := harmonicDyadicHorizon X D
    Γ ⊢[PRAAx] distanceBounded (qadd (nonprincipalAverageSum s y h q) (principalRow s y q X D))
      (characterFirst q (charClock s) y M L) (count q*rowBudget s y h X D) (num 64*rowErrorDenominator (clock s) X D) := by
  let M := harmonicDyadicMesh X D
  let L := harmonicDyadicHorizon X D
  let V := principalRow s y q X D
  let x := averageData s y h q
  let z := pairT (retainedCount y) (weightedData q (charClock s) M L (cutoffTable y))
  let B := columnSumBody matrixBody
  let A := rowBudget s y h X D
  let E := num 64*rowErrorDenominator (clock s) X D
  have pos : Γ ⊢[PRAAx] le one E := positive_product _ _ (Common.one_le_succ (num 63))
    (row_error_denominator_positive (clock s) X D hX hD)
  have hsum : Γ ⊢[PRAAx] distanceBounded (nonprincipalAverageSum s y h q) (sum B (count q) z) (count q*A) E := by
    refine sum_distance averageBody B (count q) x z A E pos (.allI (.impI ?_))
    let sh (v : PTm n) := Syn.shift v
    let s' := sh s
    let y' := sh y
    let h' := sh h
    let q' := sh q
    let X' := sh X
    let D' := sh D
    let a : PTm (n+1) := var 0
    let Δ := lt a (count q') :: Γ.map Fm.shift
    have ha : Δ ⊢[PRAAx] lt a (count q') := Prf.hyp0
    have e := sampled_average_against_character_row s' y' h' q' a X' D' (Order.shift_one_le hq).wk ha
      (Order.shift_one_le hh).wk (Order.shift_one_le hX).wk (Order.shift_one_le hD).wk (Order.shift_le hy).wk
    have r := distance_congr (average_body_at (Γ := Δ) s' y' h' q' a).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) e
    have z' : Syn.shift z = pairT (retainedCount y')
        (weightedData q' (charClock s') (harmonicDyadicMesh X' D') (harmonicDyadicHorizon X' D') (cutoffTable y')) := by
      rw [show Syn.shift z = pairT (Syn.shift (retainedCount y))
        (Syn.shift (weightedData q (charClock s) M L (cutoffTable y))) by simp only [z,shift_pairT]]
      rw [shift_retainedCount,show Syn.shift (weightedData q (charClock s) M L (cutoffTable y)) =
        weightedData q' (charClock s') (Syn.shift M) (Syn.shift L) (Syn.shift (cutoffTable y)) by
          simp only [q',s',sh,Syn.shift,subst_weightedData,subst_charClock],shift_cutoffTable]
      rw [show Syn.shift M = harmonicDyadicMesh X' D' from harmonic_mesh_shift X D,
        show Syn.shift L = harmonicDyadicHorizon X' D' from harmonic_horizon_shift X D]
    have hA : Syn.shift A = rowBudget s' y' h' X' D' := by
      simp only [A,s',y',h',X',D',sh,Syn.shift,subst_rowBudget]
    rw [z',hA]
    simpa only [Δ,a,x,B,E,s',y',h',q',X',D',sh,Syn.shift,subst_averageData,subst_count,
      rowBudget,PTm.subst_mul,PTm.subst_num,subst_rowErrorDenominator,subst_clock] using r
  have shifted := bound_congr (sum_difference_cancel_right (nonprincipalAverageSum s y h q) (sum B (count q) z) V).eqSymm
    (.eqRefl _) (.eqRefl _) hsum
  exact distance_congr (.eqRefl _) (GaussianRationalFiniteSum.sum_succ B (count q) z).eqSymm (.eqRefl _) (.eqRefl _) shifted

/-- The original sampled nonprincipal averages and the literal principal
row recover the comparator progression numerator with explicit finite
clock, mesh and unsmoothing errors. -/
theorem average_sum_against_progression (s y h q X D r : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hh : Γ ⊢[PRAAx] le one h)
    (hy : Γ ⊢[PRAAx] le one y) (hyX : Γ ⊢[PRAAx] le y X) (hD : Γ ⊢[PRAAx] le one D)
    (hc : Γ ⊢[PRAAx] le (phasePrecisionFloor (columnPrecision q r)) (charClock s)) :
    let M := harmonicDyadicMesh X D
    let L := harmonicDyadicHorizon X D
    let E := num 64*rowErrorDenominator (clock s) X D
    Γ ⊢[PRAAx] distanceBounded (qadd (nonprincipalAverageSum s y h q) (principalRow s y q X D))
      (radiusPoint (succ (count q)*harmonicWeight M (fact L) y q) (fact L))
      ((count q*rowBudget s y h X D)*pw two r+(retainedCount y*L)*E) (E*pw two r) := by
  have hX := le_trans hy hyX
  have pos := positive_product _ _ (Common.one_le_succ (num 63)) (row_error_denominator_positive (clock s) X D hX hD)
  exact distance_triangle _ _ _ _ _ _ _ pos (unit_positive r)
    (average_sum_against_character_first s y h q X D hq hh hX hD hyX)
    (character_first_against_progression q (charClock s) y X D r hq hy hyX hD hc)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedCharacterPerronAggregate
