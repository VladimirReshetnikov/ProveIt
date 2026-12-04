import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramPivotOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Rows.Gram.TerminalRowGramZeroPivot
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Bordering.TerminalHadamardScalar
import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.GaussianScalarIdentityDeterminant

/-!
# The weighted Hadamard base and induction step

The bound is on the rational real component of the actual scalar Gram
determinant. The induction step uses the actual cleared residual row table.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramHadamardStep

open_ipra exports
open LeanProofs.IPRA.Analysis
open TerminalRowGramPivotOrder (determinantValue residual_determinant_rational_eq)
open TerminalRowGramPivotDeterminant (residualColumns)
open TerminalRowGramDiagonal (diagonalValue diagonal_value_nonnegative weighted_gram_diagonal_value)
open TerminalRowGramZeroPivot (zero_pivot_determinant)
open TerminalHadamardScalar (hadamard_scalar_step power_nonnegative)
open RationalScalarPowerGaussianEmbedding (power power_zero)
open RationalArgmin (rationalEq rationalLE rationalLE_congr reflexive transitive)
open RationalArithmetic (multiply value_equality)
open RationalGaussianEmbedding (scalarZero scalarOne scalar_zero_represents embed_equal embed_zero embed_one)
open RationalSupMetric (numeratorOf denominatorOf)
open GaussianRationalL1 (nonnegative_of_lower)
open GaussianRationalSyntheticBounds (natCode natCode_nonnegative)
open GaussianScalarIdentityDeterminant (identity_det_of_entries)
open GaussianRationalSyntheticDivision (qone)

set_option autoImplicit false

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem value_zero_of_numerator_balance (d : PTm n)
    (h : Γ ⊢[PRAAx] (numeratorOf d).neg ≐ (numeratorOf d).pos) :
    Γ ⊢[PRAAx] rationalEq d scalarZero := by
  apply value_equality
  have zero := ZT.toZ_eq (scalar_zero_represents (Γ := Γ) (denominatorOf d))
  have balance := natEq h
  apply ZT.derive
  simp only [ZT.toZ_mul, ZT.toZ_ofNat] at zero ⊢
  simp only [ZT.toZ] at zero ⊢
  ipra_simps
  linear_combination -Groth.ι (Q.mk Γ (denominatorOf (scalarZero : PTm n)))*balance + zero

/-- The empty weighted Gram determinant has the correct rational base value. -/
theorem empty_gram_bound (w : PTm 2) (A b x L : PTm n) :
    Γ ⊢[PRAAx] rationalLE (determinantValue w A b zero x) (power L zero) := by
  let G := TerminalRowWeightedGram.weightedGram w A b zero x
  have empty : Γ ⊢[PRAAx] GaussianScalarIdentityDeterminant.identityEntries G zero := by
    refine .allI (.impI ?_)
    let Δ := lt (var 0) (Syn.shift (zero : PTm n)) :: Γ.map Fm.shift
    have h : Δ ⊢[PRAAx] lt (var 0) zero := by
      simpa only [Δ, Syn.shift, PTm.subst_zero] using (Prf.hyp0 : Δ ⊢[PRAAx] lt (var 0) (Syn.shift (zero : PTm n)))
    exact lt_zero_absurd _ h
  have det := identity_det_of_entries G zero empty
  have oneReal : Γ ⊢[PRAAx] fstT (qone : PTm n) ≐ scalarOne :=
    ((congrFst embed_one).eqSymm.eqTrans (fst_pair _ _)).eqTrans
      (RationalNormalForm.normalize_fixed_point _ (RationalNormalForm.normalize_well_formed _ _ (le_refl one)))
  exact rationalLE_congr ((congrFst det).eqTrans oneReal).eqSymm (power_zero L).eqSymm (reflexive _)

/-- One actual weighted Hadamard step, including the zero pivot. -/
theorem weighted_gram_hadamard_step (w : PTm 2) (A b k x L : PTm n)
    (hcap : Γ ⊢[PRAAx] rationalLE (diagonalValue w A b x zero) L)
    (hres : let d := diagonalValue w A b x zero
      Γ ⊢[PRAAx] rationalLE (determinantValue w (residualColumns w A b k x) b k x)
        (power (multiply (multiply d d) L) k)) :
    Γ ⊢[PRAAx] rationalLE (determinantValue w A b (succ k) x) (power L (succ k)) := by
  let d := diagonalValue w A b x zero
  let D := determinantValue w A b (succ k) x
  let R := determinantValue w (residualColumns w A b k x) b k x
  have hD := diagonal_value_nonnegative (Γ := Γ) w A b x zero
  have sign := nonnegative_of_lower (natCode zero) d (natCode_nonnegative zero) hD
  refine .orE (lt_or_eq_of_le sign) ?_ ?_
  · exact hadamard_scalar_step d L D R k Prf.hyp0 hcap.wk
      (residual_determinant_rational_eq w A b k x).wk hres.wk
  · have realPivot := weighted_gram_diagonal_value (Γ := Γ) w A b (succ k) x zero
      (Order.lt_succ_of_le (zero_le k))
    have zeroPivot := realPivot.wk.eqTrans
      ((embed_equal _ _ (value_zero_of_numerator_balance d Prf.hyp0)).eqTrans embed_zero)
    have zeroDet := (congrFst (zero_pivot_determinant w A b k x zeroPivot)).eqTrans RationalGaussianRealPart.real_zero
    exact rationalLE_congr zeroDet.eqSymm (.eqRefl _)
      (power_nonnegative L (succ k) (transitive hD.wk hcap.wk))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramHadamardStep
