import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalFiniteAlgebraRowAction
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalFiniteRationalAlgebra
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Ultra

/-!
# One local gauge coordinate of a lifted target vector

The input row is the specified local Weyl action of the inverse adelic
representative. Apply it to the lifted point vector in one common algebra,
then apply the exact rational inverse prime power from the target lattice.
The norm bound is independent of the length of the row.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaLocalGauge

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open StandardGaussian (readGaussian)
open TerminalFiniteAlgebraEmbedding (basisProductEntry basisProductVector readBasisVector basis_product_reads_mul)
open TerminalFiniteAlgebraRowAction (basisDotVector basis_dot_reads_sum_mul)
open TerminalFiniteRationalAlgebra (rationalBasisImages rationalBasisTable rationalBasisVector
  rational_basis_embedding_law read_rational_basis_vector)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {k d : ℕ} {E : Type*} [Field E] [Algebra ℚ E]
variable {K : Type*} [NormedField K] [CharZero K]

/-- An exact coordinate of the inverse-action row with the local prime-power scale. -/
noncomputable def rationalLocalGauge (B : Module.Basis (Fin d) ℚ E) (p : ℕ) (gain : ℤ)
    (N R V : PTm k) : PTm k :=
  basisProductVector (rationalBasisTable B) (num d)
    (rationalBasisVector B (algebraMap ℚ E ((p : ℚ) ^ (-gain))))
    (basisDotVector (rationalBasisTable B) (num d) N R V)

/-- The computed local coordinate is exactly the rescaled embedded Weyl row
applied to the supplied lift values. The inverse-action row and lift
values use the same rational basis. -/
theorem read_rational_local_gauge (f : ℂ →+* K) (B : Module.Basis (Fin d) ℚ E) (σ : E →ₐ[ℚ] K)
    (p : ℕ) (gain : ℤ) (N R V : PTm k) (e : Fin k → ℕ) :
    let basis := rationalBasisImages B σ e
    readBasisVector f (rationalLocalGauge B p gain N R V) (num d) e basis =
      (p : K) ^ (-gain) * ∑ j : Fin (termValue N e),
        readBasisVector f (entry R (num j.val)) (num d) e basis *
          readBasisVector f (entry V (num j.val)) (num d) e basis := by
  intro basis
  have law := rational_basis_embedding_law f B σ e
  unfold rationalLocalGauge
  rw [basis_product_reads_mul f _ _ _ _ e basis law, read_rational_basis_vector,
    basis_dot_reads_sum_mul f _ _ _ _ _ e basis law, AlgHom.commutes]
  congr 1
  simp

/-- In an ultrametric embedding the actual local row bound requires no
factor for the number of Weyl coordinates. The estimate is conditional on
entry bounds for the actual inverse-action row and lifted values. -/
theorem rational_local_gauge_norm_le [IsUltrametricDist K] (f : ℂ →+* K)
    (B : Module.Basis (Fin d) ℚ E) (σ : E →ₐ[ℚ] K)
    (p : ℕ) (gain : ℤ) (N R V : PTm k) (e : Fin k → ℕ)
    (A L : ℝ) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hR : ∀ j : Fin (termValue N e),
      ‖readBasisVector f (entry R (num j.val)) (num d) e (rationalBasisImages B σ e)‖ ≤ A)
    (hV : ∀ j : Fin (termValue N e),
      ‖readBasisVector f (entry V (num j.val)) (num d) e (rationalBasisImages B σ e)‖ ≤ L) :
    ‖readBasisVector f (rationalLocalGauge B p gain N R V) (num d) e (rationalBasisImages B σ e)‖ ≤
      ‖(p : K) ^ (-gain)‖ * (A * L) := by
  rw [read_rational_local_gauge f B σ p gain N R V e, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hA hL) fun t _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hR t) (hV t) (norm_nonneg _) hA

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaLocalGauge
