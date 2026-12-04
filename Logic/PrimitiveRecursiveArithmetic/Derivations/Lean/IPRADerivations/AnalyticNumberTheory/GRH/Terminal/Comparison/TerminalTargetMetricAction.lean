import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalTargetValueMetric
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalFiniteAlgebraSums
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalFiniteAlgebraProducts

/-!
# The target metric acting on the literal lifted coordinates

The source metric preserves the class block, so each output entry is
the sum of the actual coordinate vectors in that class with the rational
weights of the requested Weyl row.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTargetMetricAction

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open StandardGaussian (readGaussian readGaussian_congr)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalFiniteAlgebraEmbedding (readBasisVector)
open TerminalFiniteAlgebraProducts (read_basis_vector_of_value_eq)
open TerminalFiniteAlgebraSums (weightedBasisSum weighted_basis_sum_reads_sum)
open TerminalTargetValueMetric (rationalWeylMetric rational_weyl_metric_at)
open TerminalFiniteRationalAlgebra (read_rational_code)

open scoped BigOperators Kronecker

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {k s : ℕ} {Γ : List (Fm PTm k)}

private def weightBody : PTm 2 := entry (fstT (var 1)) (var 0)

private def valueBody : PTm 2 := entry (sndT (var 1)) (var 0)

private theorem weight_body_at (W V j : PTm k) :
    Γ ⊢[PRAAx] inst2 weightBody j (pairT W V) ≐ entry W j := by
  simp only [weightBody, inst2, subst_entry, subst_fstT, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr (fst_pair W V) (.eqRefl j)

private theorem value_body_at (W V j : PTm k) :
    Γ ⊢[PRAAx] inst2 valueBody j (pairT W V) ≐ entry V j := by
  simp only [valueBody, inst2, subst_entry, subst_sndT, Syn.subst_var, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr (snd_pair W V) (.eqRefl j)

/-- One output entry of the target metric. The input is indexed by class and
then by the Weyl coordinate within that class. -/
def targetMetricCoordinate (W V D N p i : PTm k) : PTm k :=
  weightedBasisSum weightBody valueBody D N (pairT (entry W i) (entry V p))

variable {K : Type*} [Field K]

/-- The computed metric action uses the exact Weyl row on the same original
lifted coordinates in the specified class block. -/
theorem read_target_metric_coordinate (f : ℂ →+* K) (G : Matrix (Fin s) (Fin s) ℚ)
    (V D p : PTm k) (e : Fin k → ℕ) (basis : Fin (termValue D e) → K) (i : Fin s) :
    readBasisVector f (targetMetricCoordinate (rationalWeylMetric G) V D (num s) p (num i.val)) D e basis =
      ∑ j : Fin s, (G i j : K) * readBasisVector f (cell V p (num j.val)) D e basis := by
  unfold targetMetricCoordinate
  rw [weighted_basis_sum_reads_sum, eval_numeral, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have weight := readGaussian_congr e (weight_body_at (entry (rationalWeylMetric G) (num i.val)) (entry V p) (num j.val))
  have val := StandardArithmetic.eval_eq e (value_body_at (entry (rationalWeylMetric G) (num i.val)) (entry V p) (num j.val))
  have block := readGaussian_congr e (rational_weyl_metric_at G i j)
  change readGaussian (entry (entry (rationalWeylMetric G) (num i.val)) (num j.val)) e = _ at block
  rw [weight, block, read_rational_code, map_ratCast, read_basis_vector_of_value_eq f D e basis val]
  rfl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTargetMetricAction
