import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceJointShortRows
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceJointDeterminantTwist
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceShortMinorProducts

/-!
# A common finite-field code for a source short-column coordinate

The source has one determinant twist multiplying the value of a marked
product of minors at the transformed array. Both components use the same
field and basis. The target lift and lattice-volume normalization are later
steps in the source proof.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceJointShortColumn

open_ipra exports
open TerminalFiniteAlgebraEmbedding (readBasisVector basisProductVector basis_product_reads_mul)
open TerminalFiniteRationalAlgebra (rationalBasisImages rationalBasisTable rationalBasisVector
  rational_basis_embedding_law read_rational_basis_vector)
open TerminalRationalAlgebraDeterminant (rationalDeterminantProduct)
open TerminalSourceDiagram (PrefixDiagram Assignment pairLabel)
open TerminalSourceDiagramProducts (PrefixFilling)
open TerminalSourceFibreRowAction (sourceRowAction)
open TerminalSourceJointField (jointField jointBasis jointWeightEmbedding jointRoot)
open TerminalSourceJointDeterminantTwist (read_joint_source_det_twist)
open TerminalSourceJointShortRows (read_joint_source_short_row)
open TerminalSourceRationalShortRows (shortBasisRows shortUnitArray)
open TerminalSourceShortMinorProducts (shortMinorProduct read_short_minor_product)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {Row Colour : Type} {n m d t : ℕ} {colour : Row → Colour} {colourAt : Fin m → Colour}
variable {E : Type*} [Field E] [Algebra ℚ E] [Algebra.IsAlgebraic ℚ E] [Finite Colour]
variable {K : Type*} [Field K] [CharZero K]

/-- The literal unnormalized short-column coordinate, for one original
marked filling, in the same common field at every target embedding. -/
theorem read_joint_source_short_column
    (A : PrefixDiagram Row Colour n m colour colourAt) (F : PrefixFilling A)
    (B : Module.Basis (Fin d) ℚ E) (ι : Colour → E →ₐ[ℚ] ℂ)
    (ζ : ℂ) (M : ℕ) (hM : 0 < M) (hζ : ζ ^ M = 1)
    (Y : (j : Fin m) → Fin (A.dimensions j) → Fin (A.dimensions j) → E)
    (place : Fin t ≃ Colour) {ranks : Fin t → ℕ}
    (twisted : (i : Fin t) → Matrix (Fin (ranks i)) (Fin (ranks i)) E)
    (f : ℂ →+* K) (b z : ℕ) :
    let L := jointField B ι ζ
    let C := jointBasis B ι ζ M hM hζ
    let D := num (Module.finrank ℚ L)
    let T := rationalBasisTable C
    let U := rationalBasisVector C 1
    let σ := f.toRatAlgHom.comp L.val
    let YC := fun j r a => jointWeightEmbedding B ι ζ (colourAt j) (Y j r a)
    let ZC := fun i => (twisted i).map (jointWeightEmbedding B ι ζ (place i))
    let ζC := jointRoot B ι ζ
    let yc := fun (j : Fin m) (r c : Fin (A.dimensions j)) => ∑ a : Fin (A.dimensions j),
      f (ι (colourAt j) (Y j r a)) * (f ζ ^ z) ^ b ^ pairLabel (A.enumeration (A.fibre j a).val).val c.val
    let productCode := shortMinorProduct A F T D U (shortBasisRows A C YC) (shortUnitArray A C ζC b z)
    readBasisVector f (basisProductVector T D (rationalDeterminantProduct C ZC) productCode)
      D Assignment (rationalBasisImages C σ Assignment) =
        (∏ i : Fin t, ((twisted i).map (fun x => f (ι (place i) x))).det) *
          ∏ j : Fin m, (Matrix.of (fun (r c : Fin (A.heights j)) =>
            yc j ((A.fibre j).symm (F j r)) (c.castLE (A.height_le j)))).det := by
  intro L C D T U σ YC ZC ζC yc productCode
  let basis := rationalBasisImages C σ Assignment
  have hm := rational_basis_embedding_law f C σ Assignment
  have hU : readBasisVector f U D Assignment basis = 1 :=
    (read_rational_basis_vector f C σ 1 Assignment).trans (map_one σ)
  have hY (j : Fin m) (r c : Fin (A.dimensions j)) :
      readBasisVector f (sourceRowAction A T D (shortBasisRows A C YC) (shortUnitArray A C ζC b z) j r c)
        D Assignment basis = yc j r c :=
    read_joint_source_short_row A B ι ζ M hM hζ Y f b z j r c
  have minors := read_short_minor_product f A F T D U (shortBasisRows A C YC)
    (shortUnitArray A C ζC b z) basis hm hU yc hY
  have detTwist := read_joint_source_det_twist B ι ζ M hM hζ place twisted f
  exact (basis_product_reads_mul f T D (rationalDeterminantProduct C ZC) productCode Assignment basis hm).trans
    (congrArg₂ (· * ·) detTwist minors)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceJointShortColumn
