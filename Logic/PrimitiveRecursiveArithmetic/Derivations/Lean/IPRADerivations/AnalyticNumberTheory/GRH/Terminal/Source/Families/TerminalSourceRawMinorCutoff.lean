import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceRawRestrictedMinor
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalMinorGaussianHeight
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.TerminalRowMinorDenominator

/-!
# Denominator cutoff for the norm of the selected source minor

Read the common scale from the exact restricted table. A maximal minor is
cleared by one power of this scale per column. Its squared norm and arbitrary
nonnegative powers of that norm then have a computed strict denominator bound.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRawMinorCutoff

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalCommonDenominator (hasDen subst_hasDen commonNumerator represents_at)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (qnormSq qnormSq_represents qnormSq_canonical)
open GaussianRationalPivotRowBasis (pivotRows)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRightMapRank (rightMap right_map_shape)
open GaussianRationalRowElimination (shape)
open GaussianRationalRowIndependence (transpose)
open GaussianScalarDeterminant (subst_scalarDet)
open GaussianScalarDeterminantDenominator (tableLcmDen table_lcm_den_positive table_cells_have_lcm_den)
open RationalGaussianEmbedding (scalarOne)
open RationalIntegerNormalization
  (normalize normalize_denominator normalize_preserves_value divisor_positive reduced_denominator_identity normalize_unit_denominator)
open RationalNormalForm (normalize_well_formed)
open RationalScalarPowerGaussianEmbedding (power subst_power power_zero power_succ)
open RationalSupMetric (denominatorOf subst_denominatorOf numeratorOf)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (powerCaps numeratorProduct denominatorProduct)
open TerminalMinorGaussianHeight (chargeBounds retained_minor_finite_height)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalMinorInertPrimeValuation (retainedMinor)
open TerminalRowGramDenominatorBound (minorCommonDenominator)
open TerminalRowMinor (rowMinor subst_rowMinor)
open TerminalRowMinorDenominator (minor_common_denominator_of_cells)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open TerminalSourceFamilyTable (familyAt)
open TerminalSourceRawCoefficientTrace (rawCoefficientHorizon)
open TerminalSourceRawGridGram (rawSourceGrid)
open TerminalSourceRawRestrictedMinor (supportedMinorIndex raw_source_grid_restricted_minor)

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem normalize_den_le (a : ZT n) (E : PTm n) (pos : Γ ⊢[PRAAx] le one E) :
    Γ ⊢[PRAAx] le (denominatorOf (normalize a E)) E := by
  have p := Common.one_le_of_pos (divisor_positive a E pos)
  have red := reduced_denominator_identity a E pos
  exact le_congr ((one_mul _).eqTrans (normalize_denominator a E pos).eqSymm) red.eqSymm
    (Common.mul_le_mul p (le_refl _))

private theorem multiply_den_le (x y : PTm n) :
    Γ ⊢[PRAAx] le (denominatorOf (RationalArithmetic.multiply x y)) (denominatorOf x * denominatorOf y) :=
  normalize_den_le _ _ (positive_product _ _ (RationalArgmin.denominator_positive x) (RationalArgmin.denominator_positive y))

private theorem scalar_power_den_le (x S : PTm n) :
    Γ ⊢[PRAAx] le (denominatorOf (power x S)) (pw (denominatorOf x) S) := by
  have all : Γ ⊢[PRAAx] .all (le (denominatorOf (power (Syn.shift x) (var 0)))
      (pw (denominatorOf (Syn.shift x)) (var 0))) := by
    ipra_qfind [subst_le, subst_denominatorOf, subst_power, pw, subst_ap2]
    · exact le_congr ((congrSucc (congrSnd (power_zero x))).eqTrans (normalize_unit_denominator _)).eqSymm
        (pw_zero (denominatorOf x)).eqSymm (le_refl _)
    · let x' := Syn.shift x
      let s : PTm (n+1) := var 0
      let Δ := le (denominatorOf (power x' s)) (pw (denominatorOf x') s) :: Γ.map Fm.shift
      have src := multiply_den_le (Γ := Δ) (power x' s) x'
      have eq := congrSucc (congrSnd (power_succ (Γ := Δ) x' s))
      have step := le_trans (le_congr eq.eqSymm (.eqRefl _) src)
        (Common.mul_le_mul (Prf.hyp0 : Δ ⊢[PRAAx] le (denominatorOf (power x' s))
          (pw (denominatorOf x') s)) (le_refl (denominatorOf x')))
      exact le_congr (.eqRefl _) (pw_succ (denominatorOf x') s).eqSymm step
  simpa only [subst_le, subst_denominatorOf, subst_power, pw, subst_ap2, Syn.subst_var,
    Syn.inst_zero, Syn.subst_inst_shift] using all.allE S

private theorem norm_den_le (q E : PTm n) (positive : Γ ⊢[PRAAx] le one E) (den : Γ ⊢[PRAAx] hasDen q E) :
    Γ ⊢[PRAAx] le (denominatorOf (qnormSq q)) (E * E) := by
  let a := ZT.ofNat (ComplexLogarithmRemainder.normSq (commonNumerator q E))
  let D := E * E
  have p : Γ ⊢[PRAAx] le one D := positive_product _ _ positive positive
  have code := RationalFiniteSum.canonical_equal (qnormSq q) (normalize a D) a a D D
    (qnormSq_canonical q) (normalize_well_formed _ _ p)
    (qnormSq_represents q _ E positive (represents_at q E den)) (normalize_preserves_value _ _ p) p p (.eqRefl _)
  exact le_congr (congrSucc (congrSnd code)).eqSymm (.eqRefl _) (normalize_den_le a D p)

/-- A Gaussian rational cleared by `E` has squared-norm power denominator below the literal cutoff. -/
theorem norm_power_denominator_cutoff (q E S : PTm n)
    (positive : Γ ⊢[PRAAx] le one E) (den : Γ ⊢[PRAAx] hasDen q E) :
    Γ ⊢[PRAAx] lt (denominatorOf (power (qnormSq q) S)) (succ (pw (E * E) S)) :=
  Order.lt_succ_of_le (le_trans (scalar_power_den_le (qnormSq q) S) (pw_le_pw S (norm_den_le q E positive den)))

/-- A live minor is cleared at the actual table's lcm to the number of columns. -/
theorem supported_minor_has_lcm_den (A R N j : PTm n) (hA : Γ ⊢[PRAAx] shape A R N)
    (hR : Γ ⊢[PRAAx] le one R) (hj : Γ ⊢[PRAAx] lt j (pw R N)) :
    Γ ⊢[PRAAx] hasDen (retainedMinor A R N j) (pw (tableLcmDen A) N) := by
  let E := tableLcmDen A
  have all := minor_common_denominator_of_cells A R N E hR (table_lcm_den_positive A) (table_cells_have_lcm_den A R N hA)
  have atJ : Γ ⊢[PRAAx] lt j (pw R N) ⟶ hasDen (retainedMinor A R N j) (pw E N) := by
    change Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (pw R N)) ⟶
      hasDen (GaussianScalarDeterminant.scalarDet
        (rowMinor (Syn.shift A) (digitRows (Syn.shift R) (Syn.shift N) (var 0)) (Syn.shift N)) (Syn.shift N))
        (Syn.shift (pw E N))) at all
    simpa only [Fm.subst_imp, subst_lt, subst_hasDen, retainedMinor, subst_scalarDet, subst_rowMinor, subst_digitRows,
      Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift] using all.allE j
  exact .impE atJ hj

/-- The selected source minor supplies the literal denominator cutoff on the exact restricted matrix. -/
theorem raw_source_minor_norm_cutoff (D U P r c S : PTm n)
    (hR : Γ ⊢[PRAAx] le one (length (familyAt P (succ r) c))) :
    let R := length (familyAt P (succ r) c)
    let V := succ (rawCoefficientHorizon D U P r c)
    let B := rawSourceGrid D U P r c
    let N := rank B R V
    let A := rightMap B (transpose (pivotRows B R V) N V) R V N
    let j := supportedMinorIndex A R N
    let E := pw (tableLcmDen A) N
    Γ ⊢[PRAAx] lt (denominatorOf (power (qnormSq (retainedMinor A R N j)) S)) (succ (pw (E * E) S)) := by
  intro R V B N A j E
  have found := raw_source_grid_restricted_minor (Γ := Γ) D U P r c
  exact norm_power_denominator_cutoff (retainedMinor A R N j) E S (pw_one_le (table_lcm_den_positive A) N)
    (supported_minor_has_lcm_den A R N j (right_map_shape _ _ _ _ _) hR found.andE₁)

/-- The selected source minor enters the finite height inequality at its computed cutoff.
The charge table and archimedean comparison refer to that same minor. -/
theorem raw_source_minor_finite_height (D U P r c S T Ucap Vcap : PTm n)
    (hR : Γ ⊢[PRAAx] le one (length (familyAt P (succ r) c))) :
    let R := length (familyAt P (succ r) c)
    let V := succ (rawCoefficientHorizon D U P r c)
    let B := rawSourceGrid D U P r c
    let N := rank B R V
    let A := rightMap B (transpose (pivotRows B R V) N V) R V N
    let j := supportedMinorIndex A R N
    let E := pw (tableLcmDen A) N
    let C := succ (pw (E * E) S)
    let q := retainedMinor A R N j
    (Γ ⊢[PRAAx] chargeBounds q T C S) →
    (Γ ⊢[PRAAx] le (Vcap * zabs (numeratorOf (power (qnormSq q) S)))
      (Ucap * denominatorOf (power (qnormSq q) S))) →
    (Γ ⊢[PRAAx] le (Vcap * denominatorProduct (powerCaps T C two) C)
      (Ucap * numeratorProduct (powerCaps T C two) C)) := by
  intro R V B N A j E C q charges archimedean
  have found := raw_source_grid_restricted_minor (Γ := Γ) D U P r c
  exact retained_minor_finite_height A R N j T C S Ucap Vcap found.andE₂.andE₁
    (raw_source_minor_norm_cutoff D U P r c S hR) charges archimedean

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceRawMinorCutoff
