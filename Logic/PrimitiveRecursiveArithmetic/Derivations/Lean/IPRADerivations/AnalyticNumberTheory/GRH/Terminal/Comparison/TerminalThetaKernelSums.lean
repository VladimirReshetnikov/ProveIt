import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalThetaCoordinateSum
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalThetaKernelBranch
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Comparison.TerminalSignedTableReading

/-!
# Assemble the actual finite kernel paths of a target lift coordinate

The supplied kernel matrices are indexed by the good-projection translate,
the tuple of intermediate classes, and the weak chain support point. The
initial source value depends only on the class path. Every inner summand
computes its path and branch in the same finite algebra, then receives the
weight of its original support point.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaKernelSums

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open StandardGaussian (readGaussian)
open StandardGaussianFiniteFolds (eval_numeral)
open TerminalFiniteAlgebraEmbedding (basisProductEntry readBasisVector)
open TerminalFiniteAlgebraProducts (read_basis_vector_of_value_eq)
open TerminalSignedTableReading (vectorCode vector_entry)
open TerminalThetaCoordinateSum (thetaCoordinate read_theta_coordinate)
open TerminalThetaKernelBranch (kernelBranchCoordinate)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {k g c x : ℕ}

/-- The same finite algebra and branch data for all paths contributing to
one lifted coordinate. The matrices vary with the translated endpoint
and the support point. -/
structure KernelSumInput (k g c x : ℕ) where
  table : PTm k
  width : PTm k
  widths : PTm k
  stages : PTm k
  branch : PTm k
  targetWidth : PTm k
  branchScale : PTm k
  coordinate : PTm k
  projectionWeight : Fin g → PTm k
  chainWeight : Fin x → PTm k
  kernelMatrices : Fin g → Fin c → Fin x → PTm k
  initialValue : Fin c → PTm k

/-- The computed branch response at the specified original class path,
weak support point, and right translation. -/
def pathResponse (A : KernelSumInput k g c x) (t : Fin g) (p : Fin c) (j : Fin x) : PTm k :=
  kernelBranchCoordinate A.table A.width A.widths (A.kernelMatrices t p j) (A.initialValue p)
    A.stages A.branch A.targetWidth A.branchScale A.coordinate

private def innerWeight (A : KernelSumInput k g c x) (j : Fin (c*x)) : PTm k :=
  A.chainWeight (finProdFinEquiv.symm j).2

private def innerResponse (A : KernelSumInput k g c x) (t : Fin g) (j : Fin (c*x)) : PTm k :=
  pathResponse A t (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

/-- Compute the total target coordinate from all the supplied original
kernel matrices. The flattened inner index records its class and support
point, so it retains the correct weak chain weight. -/
def thetaKernelCoordinate (A : KernelSumInput k g c x) : PTm k :=
  thetaCoordinate A.table A.width (num g) (num (c*x)) (vectorCode A.projectionWeight)
    (vectorCode (innerWeight A)) (vectorCode fun t => vectorCode (innerResponse A t))

private theorem response_at (A : KernelSumInput k g c x) (t : Fin g) (j : Fin (c*x)) :
    ([] : List (Fm PTm k)) ⊢[PRAAx] entry
      (entry (vectorCode fun t => vectorCode (innerResponse A t)) (num t.val)) (num j.val) ≐ innerResponse A t j :=
  (entry_congr (vector_entry (fun q => vectorCode (innerResponse A q)) t) (.eqRefl (num j.val))).eqTrans
    (vector_entry (innerResponse A t) j)

/-- The literal code sums the computed kernel responses over the original
class and support indices, with their actual respective weights. -/
theorem read_theta_kernel_coordinate {K : Type*} [CommRing K] (f : ℂ →+* K)
    (A : KernelSumInput k g c x) (e : Fin k → ℕ) (basis : Fin (termValue A.width e) → K)
    (h : ∀ i j, basis i * basis j = ∑ l : Fin (termValue A.width e),
      f (readGaussian (basisProductEntry A.table (num i.val) (num j.val) (num l.val)) e) * basis l) :
    readBasisVector f (thetaKernelCoordinate A) A.width e basis =
      ∑ t : Fin g, readBasisVector f (A.projectionWeight t) A.width e basis *
        ∑ p : Fin c, ∑ j : Fin x, readBasisVector f (A.chainWeight j) A.width e basis *
          readBasisVector f (pathResponse A t p j) A.width e basis := by
  unfold thetaKernelCoordinate
  rw [read_theta_coordinate f _ _ _ _ _ _ _ e basis h]
  let iG : Fin (termValue (num g : PTm k) e) ≃ Fin g := finCongr (eval_numeral _ _)
  let iX : Fin (termValue (num (c*x) : PTm k) e) ≃ Fin (c*x) := finCongr (eval_numeral _ _)
  rw [← iG.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro t _
  have ht : (iG.symm t).val = t.val := rfl
  rw [ht, read_basis_vector_of_value_eq f A.width e basis
    (StandardArithmetic.eval_eq e (vector_entry A.projectionWeight t))]
  congr 1
  rw [← iX.symm.sum_comp]
  calc
    _ = ∑ j : Fin (c*x), readBasisVector f (innerWeight A j) A.width e basis *
        readBasisVector f (innerResponse A t j) A.width e basis := by
      apply Finset.sum_congr rfl
      intro j _
      have hj : (iX.symm j).val = j.val := rfl
      rw [hj, read_basis_vector_of_value_eq f A.width e basis
        (StandardArithmetic.eval_eq e (vector_entry (innerWeight A) j)),
        read_basis_vector_of_value_eq f A.width e basis (StandardArithmetic.eval_eq e (response_at A t j))]
    _ = _ := by
      change (∑ j : Fin (c*x), (fun a : Fin c × Fin x =>
        readBasisVector f (A.chainWeight a.2) A.width e basis *
          readBasisVector f (pathResponse A t a.1 a.2) A.width e basis) (finProdFinEquiv.symm j)) = _
      let summand (a : Fin c × Fin x) := readBasisVector f (A.chainWeight a.2) A.width e basis *
        readBasisVector f (pathResponse A t a.1 a.2) A.width e basis
      exact (finProdFinEquiv.symm.sum_comp summand).trans (Fintype.sum_prod_type summand)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaKernelSums
