import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalThetaCoordinateSum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Norm bounds for the same finite lift coordinates

The original two finite sums admit an archimedean bound using the two
coefficient sums, and an ultrametric bound using the maximum bounds on
their factors. Both estimates apply to the actual finite lift code.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaCoordinateBounds

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open StandardGaussian (readGaussian)
open TerminalFiniteAlgebraEmbedding (basisProductEntry readBasisVector)
open TerminalThetaCoordinateSum (thetaCoordinate read_theta_coordinate)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {k : ℕ} {K : Type*} [NormedField K]

/-- The coordinate bound uses the actual sums of embedded source coefficients,
and a uniform bound on each supplied glued-vacuum response. -/
theorem theta_coordinate_norm_le (f : ℂ →+* K) (T D G X C Ψ P : PTm k) (e : Fin k → ℕ)
    (basis : Fin (termValue D e) → K)
    (h : ∀ i j, basis i * basis j = ∑ l : Fin (termValue D e),
      f (readGaussian (basisProductEntry T (num i.val) (num j.val) (num l.val)) e) * basis l)
    (B : ℝ)
    (hP : ∀ (t : Fin (termValue G e)) (x : Fin (termValue X e)),
      ‖readBasisVector f (entry (entry P (num t.val)) (num x.val)) D e basis‖ ≤ B) :
    ‖readBasisVector f (thetaCoordinate T D G X C Ψ P) D e basis‖ ≤
      (∑ t : Fin (termValue G e), ‖readBasisVector f (entry C (num t.val)) D e basis‖) *
        ((∑ x : Fin (termValue X e), ‖readBasisVector f (entry Ψ (num x.val)) D e basis‖) * B) := by
  rw [read_theta_coordinate f T D G X C Ψ P e basis h, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hP t x) (norm_nonneg _)

/-- At an ultrametric embedding, neither finite sum increases the maximum
bound on its summands. This is the estimate for the same code with the
specified local inputs. -/
theorem theta_coordinate_ultrametric_norm_le [IsUltrametricDist K] (f : ℂ →+* K)
    (T D G X C Ψ P : PTm k) (e : Fin k → ℕ) (basis : Fin (termValue D e) → K)
    (h : ∀ i j, basis i * basis j = ∑ l : Fin (termValue D e),
      f (readGaussian (basisProductEntry T (num i.val) (num j.val) (num l.val)) e) * basis l)
    (A Q B : ℝ) (hA : 0 ≤ A) (hQ : 0 ≤ Q) (hB : 0 ≤ B)
    (hC : ∀ t : Fin (termValue G e), ‖readBasisVector f (entry C (num t.val)) D e basis‖ ≤ A)
    (hΨ : ∀ x : Fin (termValue X e), ‖readBasisVector f (entry Ψ (num x.val)) D e basis‖ ≤ Q)
    (hP : ∀ (t : Fin (termValue G e)) (x : Fin (termValue X e)),
      ‖readBasisVector f (entry (entry P (num t.val)) (num x.val)) D e basis‖ ≤ B) :
    ‖readBasisVector f (thetaCoordinate T D G X C Ψ P) D e basis‖ ≤ A * (Q * B) := by
  rw [read_theta_coordinate f T D G X C Ψ P e basis h]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hA (mul_nonneg hQ hB))
  intro t _
  rw [norm_mul]
  refine mul_le_mul (hC t) ?_ (norm_nonneg _) hA
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hQ hB)
  intro x _
  rw [norm_mul]
  exact mul_le_mul (hΨ x) (hP t x) (norm_nonneg _) hQ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaCoordinateBounds
