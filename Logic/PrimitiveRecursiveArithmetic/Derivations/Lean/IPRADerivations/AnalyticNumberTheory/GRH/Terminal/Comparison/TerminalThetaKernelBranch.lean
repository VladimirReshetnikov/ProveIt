import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalFiniteKernelPath

/-!
# Branching at the end of an original kernel path

Apply the specified branching matrix to the actual last vector of the
path. Multiply by the field code for the source branch scalar. These
are the final operations of the original restriction before the group
projection, at its supplied border point.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaKernelBranch

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open StandardGaussian (readGaussian)
open TerminalFiniteAlgebraEmbedding (basisProductEntry basisProductVector readBasisVector basis_product_reads_mul)
open TerminalFiniteKernelMatrix (basisKernelMatrix read_basis_kernel_matrix)
open TerminalFiniteKernelPath (kernelPathPrefix)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {k : ℕ}

/-- One branch coordinate of the computed path, with the original scalar
and the actual last-stage width. -/
def kernelBranchCoordinate (T D W A V m B M S i : PTm k) : PTm k :=
  basisProductVector T D S
    (entry (basisKernelMatrix T D (entry W m) M B (kernelPathPrefix T D W A V m)) i)

/-- The computed branch coordinate reads as the specified normalized
branching row applied to the exact last vector of the same kernel path. -/
theorem read_kernel_branch_coordinate {K : Type*} [CommRing K] (f : ℂ →+* K)
    (T D W A V m B M S : PTm k) (e : Fin k → ℕ) (basis : Fin (termValue D e) → K)
    (h : ∀ i j, basis i * basis j = ∑ l : Fin (termValue D e),
      f (readGaussian (basisProductEntry T (num i.val) (num j.val) (num l.val)) e) * basis l)
    (i : Fin (termValue M e)) :
    readBasisVector f (kernelBranchCoordinate T D W A V m B M S (num i.val)) D e basis =
      readBasisVector f S D e basis * ∑ j : Fin (termValue (entry W m) e),
        readBasisVector f (entry (entry B (num i.val)) (num j.val)) D e basis *
          readBasisVector f (entry (kernelPathPrefix T D W A V m) (num j.val)) D e basis := by
  unfold kernelBranchCoordinate
  rw [basis_product_reads_mul f _ _ _ _ e basis h,
    read_basis_kernel_matrix f _ _ _ _ _ _ e basis h i]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaKernelBranch
