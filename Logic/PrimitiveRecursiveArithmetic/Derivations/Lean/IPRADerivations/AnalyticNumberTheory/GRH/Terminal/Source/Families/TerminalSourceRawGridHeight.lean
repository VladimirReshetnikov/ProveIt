import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceRawCoefficientTrace
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianUniformFiniteSumBound
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapComposition
import IPRADerivations.Analysis.RationalArithmetic.Representations.GaussianRationalCommonDenominator
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalReciprocal

/-!
# Row and column bounds for an interpolated raw coefficient

Clear the selected row of determinant evaluations and the selected
column of interpolation weights separately. A sum of the cleared
Gaussian L1 norms bounds each entry on its actual common denominator.
The literal finite dot product then gives the coefficient bound.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRawGridHeight

open_ipra exports
open LeanProofs.ConciseIPRA.PTm (succ subst_succ)
open LeanProofs.IPRA.Analysis.GaussianL1 (norm1 subst_norm1 normSq_le_norm1_square)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianRationalNormalization (denominator subst_denominator clearPoint subst_clearPoint
  clearPoint_clearing denominator_positive cofactor_clears)
open LeanProofs.IPRA.Analysis.GaussianRationalCommonDenominator (hasDen subst_hasDen has_den_congr
  qmul_has_den termsHaveDen sum_has_den)
open LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded subst_bounded bounded_of_same_denominator)
open LeanProofs.IPRA.Analysis.GaussianRationalReciprocal (bound_congr bounded_product)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (positive_product)
open LeanProofs.IPRA.Analysis.RationalIntegerNormalization (positive_form)
open LeanProofs.IPRA.Analysis.RationalArgmin renaming denominator_positive → scalar_denominator_positive
open LeanProofs.IPRA.Analysis.GaussianRationalMatrixFiniteSums (scalarDot scalarBody scalarData subst_scalarData scalar_body_at)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap right_map_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapComposition (columnVector subst_columnVector column_vector_at)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (table_row_length)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteGridIdentity (gridPoint)
open LeanProofs.IPRA.Analysis.GaussianUniformFiniteSumBound (summandsBounded uniform_sum_bound)
open LeanProofs.IPRA.Analysis.GaussianTranslatedNonconstant (recode)
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (sum)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open TerminalBorderingColumns (columnCount)
open TerminalDiagramRadix (diagramRadix)
open TerminalFillingDiagramRows (diagramPolynomials)
open TerminalFillingPaddedCoefficients (fillingGrid interpolationMatrix filling_grid_at)
open TerminalFillingPolynomialProduct (fillingValue)
open TerminalFillingPolynomialRows (coefficientTable)
open TerminalSourceFamilyTable (profile familyAt)
open TerminalSourceRawCoefficientTrace (rawCoefficientHorizon rawGridCoefficientAgreement raw_grid_coefficient_at)
open TerminalSourceRawFibreMarking (rawFibreMarking)

open scoped Fm

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def clearedBudgetBody : PTm 2 := norm1 (clearPoint (var 1) (var 0))

/-- Sum of the L1 sizes of the cleared numerators of this vector. -/
def clearedVectorBudget (P : PTm n) : PTm n := ap2 (sumF clearedBudgetBody) (length P) P

ipra_subst clearedVectorBudget [subst_ap2, subst_length]

/-- Each actual entry is bounded and cleared by its own vector data. -/
theorem vector_entry_height (P j : PTm n) (hj : Γ ⊢[PRAAx] lt j (length P)) :
    Γ ⊢[PRAAx] bounded (entry P j) (clearedVectorBudget P) (denominator P) ⋏
      hasDen (entry P j) (denominator P) := by
  have size : inst2 clearedBudgetBody j P = norm1 (clearPoint P j) := by
    simp only [clearedBudgetBody, inst2, subst_norm1, subst_clearPoint, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  have cap : Γ ⊢[PRAAx] le (norm1 (clearPoint P j)) (clearedVectorBudget P) := by
    have h := term_le_sum clearedBudgetBody (x := P) hj
    simpa only [size, clearedVectorBudget] using h
  have point := clearPoint_clearing P j (entry P j) hj (.eqRefl _)
  exact (bounded_of_same_denominator (denominator_positive P) point
        (le_trans (normSq_le_norm1_square _) (Common.mul_le_mul cap cap))).andI
    ((dvd_of_eq' (positive_form (scalar_denominator_positive _)) (cofactor_clears .real P j hj).eqSymm).andI
      (dvd_of_eq' (positive_form (scalar_denominator_positive _)) (cofactor_clears .imag P j hj).eqSymm))

/-- The product scale clears the result. Its radius uses both actual
cleared vector budgets and the common inner length. -/
def rowColumnHeight (V W N i e q : PTm n) : Fm PTm n :=
  let R := entry V i
  let C := columnVector W N e
  let scale := denominator R * denominator C
  let budget := N * (clearedVectorBudget R * clearedVectorBudget C)
  le one scale ⋏ (hasDen q scale ⋏ bounded q budget scale)

private theorem row_column_height_congr (V W N i e q q' : PTm n) (eq : Γ ⊢[PRAAx] q ≐ q')
    (height : Γ ⊢[PRAAx] rowColumnHeight V W N i e q) : Γ ⊢[PRAAx] rowColumnHeight V W N i e q' :=
  height.andE₁.andI ((has_den_congr eq (.eqRefl _) height.andE₂.andE₁).andI
    (bound_congr eq (.eqRefl _) (.eqRefl _) height.andE₂.andE₂))

/-- Bound the exact right-map cell by its selected row and column
without replacing either table by a larger enclosing matrix. -/
theorem right_map_row_column_height (V W M N K i e : PTm n)
    (hi : Γ ⊢[PRAAx] lt i M) (he : Γ ⊢[PRAAx] lt e K) (len : Γ ⊢[PRAAx] length (entry V i) ≐ N) :
    Γ ⊢[PRAAx] rowColumnHeight V W N i e (cell (rightMap V W M N K) i e) := by
  let R := entry V i
  let C := columnVector W N e
  let scale := denominator R * denominator C
  let budget := clearedVectorBudget R * clearedVectorBudget C
  let x := scalarData V W i e
  have positive : Γ ⊢[PRAAx] le one scale :=
    positive_product _ _ (denominator_positive R) (denominator_positive C)
  have every : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift N) ⟶
      (bounded (inst2 scalarBody (var 0) (Syn.shift x)) (Syn.shift budget) (Syn.shift scale) ⋏
        hasDen (inst2 scalarBody (var 0) (Syn.shift x)) (Syn.shift scale))) := by
    refine .allI (.impI ?_)
    let V' := Syn.shift V
    let W' := Syn.shift W
    let N' := Syn.shift N
    let i' := Syn.shift i
    let e' := Syn.shift e
    let s : PTm (n+1) := var 0
    let R' := entry V' i'
    let C' := columnVector W' N' e'
    let Δ := lt s N' :: Γ.map Fm.shift
    have lengthR : Δ ⊢[PRAAx] length R' ≐ N' := by
      have h : Δ ⊢[PRAAx] (length R ≐ N).shift := len.shift.wk
      simpa only [R, R', V', i', N', Fm.shift, Fm.subst_eq, Syn.shift, subst_length, subst_entry] using h
    have lengthC : Δ ⊢[PRAAx] length C' ≐ N' := sequence_length _ _ _
    have row := vector_entry_height R' s (lt_congr (.eqRefl _) lengthR.eqSymm (Prf.hyp0 : Δ ⊢[PRAAx] lt s N'))
    have col := vector_entry_height C' s (lt_congr (.eqRefl _) lengthC.eqSymm (Prf.hyp0 : Δ ⊢[PRAAx] lt s N'))
    have read := column_vector_at W' N' s e' (Prf.hyp0 : Δ ⊢[PRAAx] lt s N')
    have pR : Δ ⊢[PRAAx] le one (denominator R') := denominator_positive R'
    have pC : Δ ⊢[PRAAx] le one (denominator C') := denominator_positive C'
    have norm := bounded_product _ _ _ _ _ _ pR pC row.andE₁
      (bound_congr read (.eqRefl _) (.eqRefl _) col.andE₁)
    have den := qmul_has_den _ _ _ _ pR pC row.andE₂ (has_den_congr read (.eqRefl _) col.andE₂)
    have scalar := scalar_body_at (Γ := Δ) V' W' i' e' s
    have both := (bound_congr scalar.eqSymm (.eqRefl _) (.eqRefl _) norm).andI
      (has_den_congr scalar.eqSymm (.eqRefl _) den)
    simpa only [Δ, R', C', R, C, x, scale, budget, N', V', W', i', e', s, Syn.shift, subst_scalarData,
      subst_entry, subst_columnVector, subst_denominator, subst_clearedVectorBudget, PTm.subst_mul] using both
  have norm : Γ ⊢[PRAAx] summandsBounded scalarBody N x budget scale := by
    refine .allI (.impI ?_)
    exact (Prf.impE every.allOpen.wk Prf.hyp0).andE₁
  have den : Γ ⊢[PRAAx] termsHaveDen scalarBody N x scale := by
    refine .allI (.impI ?_)
    exact (Prf.impE every.allOpen.wk Prf.hyp0).andE₂
  have dot : Γ ⊢[PRAAx] rowColumnHeight V W N i e (scalarDot V W N i e) :=
    positive.andI ((sum_has_den _ _ _ _ positive den).andI (uniform_sum_bound _ _ _ _ _ positive norm))
  exact row_column_height_congr V W N i e _ _ (right_map_cell V W M N K i e hi he).eqSymm dot

/-- The actual marked determinant product at a grid point is bounded
on the denominator computed from its own grid row. -/
theorem raw_evaluated_grid_height (D U S r c i s : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (length (familyAt S (succ r) c)))
    (hs : Γ ⊢[PRAAx] lt s (succ (rawCoefficientHorizon D U S r c))) :
    let d := columnCount (profile S r c)
    let F := familyAt S (succ r) c
    let G := diagramPolynomials D (rawFibreMarking D U F d) d (length F)
    let b := diagramRadix D d
    let H := rawCoefficientHorizon D U S r c
    let R := entry (fillingGrid G b d (length F) H) i
    let q := fillingValue (entry G i) b d (gridPoint s)
    Γ ⊢[PRAAx] bounded q (clearedVectorBudget R) (denominator R) ⋏ hasDen q (denominator R) := by
  intro d F G b H R q
  let V := fillingGrid G b d (length F) H
  have len : Γ ⊢[PRAAx] length (entry V i) ≐ succ H := table_row_length _ _ _ _ _ hi
  have h := vector_entry_height R s (lt_congr (.eqRefl _) len.eqSymm hs)
  have read : Γ ⊢[PRAAx] entry R s ≐ q := filling_grid_at G b d (length F) H i s hi hs
  exact (bound_congr read (.eqRefl _) (.eqRefl _) h.andE₁).andI (has_den_congr read (.eqRefl _) h.andE₂)

/-- The normalized marked coefficient is controlled by the actual
interpolation input row and column at the common horizon. -/
theorem raw_grid_coefficient_height (D U S r c i e : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (length (familyAt S (succ r) c)))
    (he : Γ ⊢[PRAAx] le e (rawCoefficientHorizon D U S r c)) :
    let d := columnCount (profile S r c)
    let F := familyAt S (succ r) c
    let G := diagramPolynomials D (rawFibreMarking D U F d) d (length F)
    let b := diagramRadix D d
    let H := rawCoefficientHorizon D U S r c
    let N := length F
    let q := recode (cell (coefficientTable G b d N H) i e)
    Γ ⊢[PRAAx] rowColumnHeight (fillingGrid G b d N H) (interpolationMatrix H) (succ H) i e q := by
  intro d F G b H N q
  let V := fillingGrid G b d N H
  let W := interpolationMatrix H
  have len : Γ ⊢[PRAAx] length (entry V i) ≐ succ H := table_row_length _ _ _ _ _ hi
  have grid := right_map_row_column_height V W N (succ H) (succ H) i e hi (Order.lt_succ_of_le he) len
  exact row_column_height_congr V W (succ H) i e _ q
    (raw_grid_coefficient_at D U S r c i e hi he).eqSymm grid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRawGridHeight
