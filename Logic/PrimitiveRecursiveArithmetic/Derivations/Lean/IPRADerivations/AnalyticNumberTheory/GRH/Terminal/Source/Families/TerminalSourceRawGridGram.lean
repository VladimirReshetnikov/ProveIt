import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceRawCoefficientTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingGramLower

/-!
# The weighted Gram lower bound on the actual source value grid

The original identity action on the increasing-filling values returns the raw
marked grid. Pivot rows of that exact table give a full-rank frame for applying
the ambient lower bound at the restricted table's computed denominator.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRawGridGram

open_ipra exports
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap subst_rightMap right_map_shape)
open LeanProofs.IPRA.Analysis.GaussianRationalRowElimination (shape subst_shape)
open LeanProofs.IPRA.Analysis.GaussianRationalRowIndependence (transpose)
open LeanProofs.IPRA.Analysis.GaussianRationalRankNullityCriterion (rank subst_rank)
open LeanProofs.IPRA.Analysis.GaussianRationalPivotRowBasis
  (pivotRows subst_pivotRows pivot_rows_shape pivot_rows_null_iff)
open LeanProofs.IPRA.Analysis.GaussianRationalRankKernelComparison (sameKernel rank_eq_of_same_kernel)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminant (scalarDet)
open LeanProofs.IPRA.Analysis.GaussianScalarDeterminantDenominator (tableLcmDen subst_tableLcmDen)
open LeanProofs.IPRA.Analysis.RationalIntegerNormalization (normalize subst_normalize)
open LeanProofs.IPRA.Analysis.RationalArgmin (rationalLE rationalLE_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationFactorialBound (factorial)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalBorderingColumns (columnCount)
open TerminalDiagramRadix (diagramRadix)
open TerminalFillingDiagramGrid (identityMatrix increasingPolynomials diagram_value_grid_eq)
open TerminalFillingDiagramRows (diagramPolynomials)
open TerminalFillingGramLower (ambient_lower_on_marked_coordinates)
open TerminalFillingGramTransport (coordinateGram)
open TerminalFillingPaddedCoefficients (fillingGrid)
open TerminalFillingProductAction (fillingValid retainedFillingCount)
open TerminalFillingValueRows (valueRows)
open TerminalRowCoordinateSupport (ambientOmegaProduct ambientData subst_ambientData)
open TerminalRowSpanWeight (validityData)
open TerminalSourceFamilyTable (profile familyAt)
open TerminalSourceRawCoefficientTrace (rawCoefficientHorizon)
open TerminalSourceRawFibreCoverage (rawFibreCoverage raw_fibre_marking_valid)
open TerminalSourceRawFibreMarking (rawFibreMarking)

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual grid specialization of the raw marking, at the same horizon
used by the coefficient comparison. -/
def rawSourceGrid (D U S r c : PTm n) : PTm n :=
  let d := columnCount (profile S r c)
  let F := familyAt S (succ r) c
  let P := rawFibreMarking D U F d
  fillingGrid (diagramPolynomials D P d (length F)) (diagramRadix D d) d (length F)
    (rawCoefficientHorizon D U S r c)

/-- Applying the original identity action to the evaluated increasing products
gives the literal raw grid as a table code. -/
theorem raw_specialized_source_value_rows (D U S r c : PTm n)
    (valid : Γ ⊢[PRAAx] fillingValid D (columnCount (profile S r c)))
    (cover : Γ ⊢[PRAAx] rawFibreCoverage D U (familyAt S (succ r) c) (columnCount (profile S r c))) :
    let d := columnCount (profile S r c)
    let F := familyAt S (succ r) c
    let P := rawFibreMarking D U F d
    let b := diagramRadix D d
    let H := rawCoefficientHorizon D U S r c
    let R := retainedFillingCount D d
    let X := fillingGrid (increasingPolynomials D d) b d R H
    Γ ⊢[PRAAx] valueRows (identityMatrix D P d (length F)) X (length F) R (succ H) ≐ rawSourceGrid D U S r c := by
  intro d F P b H R X
  exact diagram_value_grid_eq D P b d (length F) H valid (raw_fibre_marking_valid D U F d cover)

private theorem pivot_rows_full_rank (B m V : PTm n) (hB : Γ ⊢[PRAAx] shape B m V) :
    let k := rank B m V
    let W := pivotRows B m V
    Γ ⊢[PRAAx] shape W k V ⋏ (rank W k V ≐ k ⋏ sameKernel W B k m V) := by
  intro k W
  have shapeW := pivot_rows_shape B m V hB
  have kernel : Γ ⊢[PRAAx] sameKernel W B k m V := by
    refine .allI ?_
    have shape' : Γ.map Fm.shift ⊢[PRAAx] shape (Syn.shift B) (Syn.shift m) (Syn.shift V) := by
      simpa only [Fm.shift, Syn.shift, subst_shape] using hB.shift
    simpa only [W, k, Syn.shift, subst_rank, subst_pivotRows] using
      pivot_rows_null_iff (Syn.shift B) (Syn.shift m) (Syn.shift V) (var 0) shape'
  exact shapeW.andI ((rank_eq_of_same_kernel W B k m V shapeW hB kernel).andI kernel)

/-- The pivot basis of the literal value grid is full rank. Its size is
computed from that grid and its right kernel is the original grid's kernel. -/
theorem raw_source_grid_pivot_basis (D U S r c : PTm n)
    (valid : Γ ⊢[PRAAx] fillingValid D (columnCount (profile S r c)))
    (cover : Γ ⊢[PRAAx] rawFibreCoverage D U (familyAt S (succ r) c) (columnCount (profile S r c))) :
    let m := length (familyAt S (succ r) c)
    let V := succ (rawCoefficientHorizon D U S r c)
    let B := rawSourceGrid D U S r c
    let k := rank B m V
    let W := pivotRows B m V
    Γ ⊢[PRAAx] shape W k V ⋏ (rank W k V ≐ k ⋏ sameKernel W B k m V) := by
  intro m V B k W
  have same := raw_specialized_source_value_rows D U S r c valid cover
  have hB : Γ ⊢[PRAAx] shape B m V := by
    let P : Fm PTm (n+1) := shape (var 0) (Syn.shift m) (Syn.shift V)
    ipra_simpa_inst [P, subst_shape] using Prf.eqSubst1 P same (by
      ipra_simpa_inst [P, subst_shape, valueRows] using (right_map_shape (Γ := Γ) _ _ _ _ _))
  exact pivot_rows_full_rank B m V hB

/-- Apply the ambient weighted Gram bound to the original raw grid and the computed pivot frame.
The denominator comes from the restriction of the raw table that supplies the ambient cut product. -/
theorem raw_source_grid_ambient_gram_lower (w : PTm 2) (D U S r c x : PTm n)
    (valid : Γ ⊢[PRAAx] fillingValid D (columnCount (profile S r c)))
    (cover : Γ ⊢[PRAAx] rawFibreCoverage D U (familyAt S (succ r) c) (columnCount (profile S r c)))
    (hm : Γ ⊢[PRAAx] le one (length (familyAt S (succ r) c))) :
    let d := columnCount (profile S r c)
    let F := familyAt S (succ r) c
    let P := rawFibreMarking D U F d
    let b := diagramRadix D d
    let H := rawCoefficientHorizon D U S r c
    let R := retainedFillingCount D d
    let X := fillingGrid (increasingPolynomials D d) b d R H
    let m := length F
    let V := succ H
    let B := rawSourceGrid D U S r c
    let k := rank B m V
    let W := pivotRows B m V
    let T := transpose W k V
    let Q := pw (tableLcmDen (rightMap B T m V k)) k
    Γ ⊢[PRAAx] rationalLE
      (normalize (ZT.ofNat (ambientOmegaProduct w B m V k x)) (factorial k * (Q * Q)))
      (fstT (scalarDet (coordinateGram w (identityMatrix D P d m) (rightMap X T R V k) m R k x) k)) := by
  intro d F P b H R X m V B k W T Q
  let I := identityMatrix D P d m
  let Y := valueRows I X m R V
  have equal : Γ ⊢[PRAAx] Y ≐ B := raw_specialized_source_value_rows D U S r c valid cover
  have frame := raw_source_grid_pivot_basis D U S r c valid cover
  have h := ambient_lower_on_marked_coordinates w I X W m R V k x frame.andE₁ frame.andE₂.andE₁ hm
  have cut : Γ ⊢[PRAAx] ambientOmegaProduct w Y m V k x ≐ ambientOmegaProduct w B m V k x := by
    unfold ambientOmegaProduct validityData ambientData
    exact congrAp2 _ (.eqRefl k)
      (congrPairT (.eqRefl _) (congrPairT (.eqRefl _) (congrPairT (.eqRefl _)
        (congrPairT (.eqRefl _) (congrPairT (.eqRefl _) (congrPairT equal (.eqRefl _)))))))
  have den : Γ ⊢[PRAAx] tableLcmDen (rightMap Y T m V k) ≐ tableLcmDen (rightMap B T m V k) := by
    ipra_congr (tableLcmDen (rightMap (var 0) (var 1) (var 2) (var 3) (var 4)) : PTm 5)
      with [equal, .eqRefl T, .eqRefl m, .eqRefl V, .eqRefl k]
  have e := congrPw den (.eqRefl k)
  have lhs : Γ ⊢[PRAAx] normalize (ZT.ofNat (ambientOmegaProduct w Y m V k x))
      (factorial k * (pw (tableLcmDen (rightMap Y T m V k)) k * pw (tableLcmDen (rightMap Y T m V k)) k)) ≐
      normalize (ZT.ofNat (ambientOmegaProduct w B m V k x)) (factorial k * (Q * Q)) := by
    ipra_congr (normalize (ZT.ofNat (var 0)) (var 1 * (var 2 * var 2)) : PTm 3)
      with [cut, .eqRefl (factorial k), e]
  exact rationalLE_congr lhs (.eqRefl _) h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRawGridGram
