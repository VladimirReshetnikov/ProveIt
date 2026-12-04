import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalTargetMetricAction
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalFiniteAlgebraRowAction
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalSignedTableReading

/-!
# The target metric pairing in the same finite algebra

Use the rational target metric on the right value vector. The left
coordinates are supplied after conjugation for the particular embedding
being read. Each class pairs within its original Weyl block, and the
outer sum is over the original class list.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTargetMetricPairing

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision (qone subst_qone)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open ComplexPhaseReading (read_qone)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalFiniteAlgebraEmbedding (basisProductEntry readBasisVector)
open TerminalFiniteAlgebraProducts (read_basis_vector_of_value_eq)
open TerminalFiniteAlgebraRowAction (basisDotVector basis_dot_reads_sum_mul)
open TerminalFiniteAlgebraSums (weightedBasisSum weighted_basis_sum_reads_sum)
open TerminalSignedTableReading (vectorCode vector_entry)
open TerminalTargetMetricAction (targetMetricCoordinate read_target_metric_coordinate)
open TerminalTargetValueMetric (rationalWeylMetric)

open scoped BigOperators Kronecker Matrix

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {k c s : ℕ}

private def metricBlock (W V D : PTm k) (p : Fin c) (s : ℕ) : PTm k :=
  vectorCode fun i : Fin s => targetMetricCoordinate W V D (num s) (num p.val) (num i.val)

private def metricBlockPair (T D W U V : PTm k) (s : ℕ) (p : Fin c) : PTm k :=
  basisDotVector T D (num s) (entry U (num p.val)) (metricBlock W V D p s)

private def blockPairList (T D W U V : PTm k) (c s : ℕ) : PTm k :=
  vectorCode fun p : Fin c => metricBlockPair T D W U V s p

private def blockBody : PTm 2 := entry (var 1) (var 0)

/-- Compute the full target value metric pairing in one common field. `U` is
the supplied left coordinate array, to be read as the conjugated one for
a Hermitian pairing. `V` is the actual right coordinate array. -/
def targetMetricPairing (T D W U V : PTm k) (c s : ℕ) : PTm k :=
  weightedBasisSum qone blockBody D (num c) (blockPairList T D W U V c s)

variable {K : Type*} [Field K]

/-- The literal field code computes exactly the source value metric pairing
when the left coordinates read as the conjugates at the selected
embedding. The identity on classes is already accounted for by using
the actual individual class blocks. -/
theorem read_target_metric_pairing (f : ℂ →+* K) (G : Matrix (Fin s) (Fin s) ℚ)
    (T D U V : PTm k) (e : Fin k → ℕ) (basis : Fin (termValue D e) → K)
    (h : ∀ i j, basis i * basis j = ∑ l : Fin (termValue D e),
      f (readGaussian (basisProductEntry T (num i.val) (num j.val) (num l.val)) e) * basis l)
    (u : Fin c → Fin s → K)
    (hU : ∀ p i, readBasisVector f (cell U (num p.val) (num i.val)) D e basis = u p i) :
    readBasisVector f (targetMetricPairing T D (rationalWeylMetric G) U V c s) D e basis =
      ∑ p : Fin c, ∑ i : Fin s, u p i *
        ∑ j : Fin s, (G i j : K) * readBasisVector f (cell V (num p.val) (num j.val)) D e basis := by
  unfold targetMetricPairing
  rw [weighted_basis_sum_reads_sum, eval_numeral, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro p _
  let W := rationalWeylMetric (k := k) G
  have code : ([] : List (Fm PTm k)) ⊢[PRAAx] inst2 blockBody (num p.val) (blockPairList T D W U V c s) ≐
      metricBlockPair T D W U V s p := by
    unfold blockPairList
    simpa only [blockBody, inst2, subst_entry, Syn.subst_var, Matrix.cons_val_one, Matrix.cons_val_zero] using
      vector_entry (fun q : Fin c => metricBlockPair T D W U V s q) p
  have oneWeight : readGaussian (inst2 (qone : PTm 2) (num p.val) (blockPairList T D W U V c s)) e = 1 := by
    simp only [inst2, subst_qone, read_qone]
  change f (readGaussian (inst2 (qone : PTm 2) (num p.val) (blockPairList T D W U V c s)) e) *
      readBasisVector f (inst2 blockBody (num p.val) (blockPairList T D W U V c s)) D e basis = _
  rw [oneWeight, map_one, _root_.one_mul]
  have block := read_basis_vector_of_value_eq f D e basis (StandardArithmetic.eval_eq e code)
  change readBasisVector f (inst2 blockBody (num p.val) (blockPairList T D W U V c s)) D e basis = _ at block
  rw [block, metricBlockPair, basis_dot_reads_sum_mul f _ _ _ _ _ e basis h]
  let ix : Fin (termValue (num s : PTm k) e) ≃ Fin s := finCongr (eval_numeral _ _)
  rw [← ix.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (ix.symm i).val = i.val := rfl
  have metricCode : ([] : List (Fm PTm k)) ⊢[PRAAx]
      entry (metricBlock W V D p s) (num i.val) ≐
        targetMetricCoordinate W V D (num s) (num p.val) (num i.val) := by
    unfold metricBlock
    exact vector_entry _ i
  rw [hi, read_basis_vector_of_value_eq f D e basis (StandardArithmetic.eval_eq e metricCode),
    read_target_metric_coordinate f G V D (num p.val) e basis i]
  change readBasisVector f (cell U (num p.val) (num i.val)) D e basis * _ = _
  rw [hU]

/-- The same computed pairing written as the original Kronecker metric on
pairs of class and Weyl indices. -/
theorem read_target_kronecker_pairing (f : ℂ →+* K) (G : Matrix (Fin s) (Fin s) ℚ)
    (T D U V : PTm k) (e : Fin k → ℕ) (basis : Fin (termValue D e) → K)
    (h : ∀ i j, basis i * basis j = ∑ l : Fin (termValue D e),
      f (readGaussian (basisProductEntry T (num i.val) (num j.val) (num l.val)) e) * basis l)
    (u : Fin c × Fin s → K)
    (hU : ∀ p i, readBasisVector f (cell U (num p.val) (num i.val)) D e basis = u (p,i)) :
    readBasisVector f (targetMetricPairing T D (rationalWeylMetric G) U V c s) D e basis =
      u ⬝ᵥ (((1 : Matrix (Fin c) (Fin c) ℚ) ⊗ₖ G).map (fun q : ℚ => (q : K))) *ᵥ
        (fun a => readBasisVector f (cell V (num a.1.val) (num a.2.val)) D e basis) := by
  classical
  rw [read_target_metric_pairing f G T D U V e basis h (fun p i => u (p,i)) hU]
  simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.one_apply,
    apply_ite (fun q : ℚ => (q : K))]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTargetMetricPairing
