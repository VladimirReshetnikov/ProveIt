import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Geometry.TerminalSourceDiagram
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceJointField
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.FiniteAlgebra.TerminalRationalAlgebraDeterminant

/-!
# The original short-column determinant twist in the joint field

Each place supplies its own short basis at the source's powered class
representative. The same rational coordinates simultaneously implement the
product of mapped determinants in every target embedding.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceJointDeterminantTwist

open_ipra exports
open TerminalFiniteAlgebraEmbedding (readBasisVector)
open TerminalFiniteRationalAlgebra (rationalBasisImages)
open TerminalRationalAlgebraDeterminant (rationalDeterminantProduct read_rational_determinant_product)
open TerminalSourceDiagram (Assignment)
open TerminalSourceJointField (jointField jointBasis jointWeightEmbedding)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {E : Type*} [Field E] [Algebra ℚ E] [Algebra.IsAlgebraic ℚ E]
variable {K : Type*} [Field K] [CharZero K] {Colour : Type*} [Finite Colour]
variable {d t : ℕ}

/-- At each place the matrix corresponds to the original independently
twisted class representative. The code reads precisely the source
determinant factor under any target embedding. -/
theorem read_joint_source_det_twist (B : Module.Basis (Fin d) ℚ E)
    (ι : Colour → E →ₐ[ℚ] ℂ) (ζ : ℂ) (M : ℕ) (hM : 0 < M) (hζ : ζ ^ M = 1)
    (place : Fin t ≃ Colour) {m : Fin t → ℕ}
    (Y : (j : Fin t) → Matrix (Fin (m j)) (Fin (m j)) E) (f : ℂ →+* K) :
    let L := jointField B ι ζ
    let C := jointBasis B ι ζ M hM hζ
    let σ := f.toRatAlgHom.comp L.val
    let YC := fun j => (Y j).map (jointWeightEmbedding B ι ζ (place j))
    readBasisVector f (rationalDeterminantProduct C YC) (num (Module.finrank ℚ L)) Assignment
      (rationalBasisImages C σ Assignment) =
        ∏ j : Fin t, ((Y j).map (fun x => f (ι (place j) x))).det := by
  intro L C σ YC
  have read := read_rational_determinant_product f C σ Assignment YC
  refine read.trans (Finset.prod_congr rfl fun j _ => ?_)
  exact (RingHom.map_det σ.toRingHom (YC j)).trans (congrArg Matrix.det rfl)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceJointDeterminantTwist
