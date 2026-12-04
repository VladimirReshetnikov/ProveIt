import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceJointField
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceRationalShortRows

/-!
# A single literal source row code for all target embeddings

Combine the common field of the original weight embeddings and the unit
node with the exact rational short-basis row evaluator. The same field
coordinates work under each subsequent complex or p-adic embedding.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceJointShortRows

open_ipra exports
open TerminalFiniteAlgebraEmbedding (readBasisVector)
open TerminalFiniteRationalAlgebra (rationalBasisImages rationalBasisTable)
open TerminalSourceDiagram (PrefixDiagram Assignment pairLabel)
open TerminalSourceFibreRowAction (sourceRowAction)
open TerminalSourceJointField (jointField jointBasis jointWeightEmbedding jointRoot
  jointWeightEmbedding_value jointRoot_value)
open TerminalSourceRationalShortRows (shortBasisRows shortUnitArray read_rational_source_short_row)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {Row Colour : Type} {n m d : ℕ} {colour : Row → Colour} {colourAt : Fin m → Colour}
variable {E : Type*} [Field E] [Algebra ℚ E] [Algebra.IsAlgebraic ℚ E]
variable {K : Type*} [Field K] [CharZero K]

/-- For every embedding used after the source weight embeddings, the same
literal field-vector computation is the corresponding original short-basis
action on the source variable column. -/
theorem read_joint_source_short_row [Finite Colour]
    (A : PrefixDiagram Row Colour n m colour colourAt) (B : Module.Basis (Fin d) ℚ E)
    (ι : Colour → E →ₐ[ℚ] ℂ) (ζ : ℂ) (M : ℕ) (hM : 0 < M) (hζ : ζ ^ M = 1)
    (Y : (j : Fin m) → Fin (A.dimensions j) → Fin (A.dimensions j) → E)
    (f : ℂ →+* K) (b z : ℕ) (j : Fin m) (r c : Fin (A.dimensions j)) :
    let L := jointField B ι ζ
    let C := jointBasis B ι ζ M hM hζ
    let σ := f.toRatAlgHom.comp L.val
    let YC := fun j r a => jointWeightEmbedding B ι ζ (colourAt j) (Y j r a)
    let ζC := jointRoot B ι ζ
    let D := num (Module.finrank ℚ L)
    readBasisVector f
      (sourceRowAction A (rationalBasisTable C) D (shortBasisRows A C YC) (shortUnitArray A C ζC b z) j r c)
      D Assignment (rationalBasisImages C σ Assignment) =
        ∑ a : Fin (A.dimensions j), f (ι (colourAt j) (Y j r a)) *
          (f ζ ^ z) ^ b ^ pairLabel (A.enumeration (A.fibre j a).val).val c.val := by
  intro L C σ YC ζC D
  have read := read_rational_source_short_row f A C σ YC ζC b z j r c
  exact read.trans (Finset.sum_congr rfl fun a _ => by
    have hY : σ (YC j r a) = f (ι (colourAt j) (Y j r a)) := rfl
    have hζ' : σ ζC = f ζ := rfl
    exact congrArg₂ (fun x u => x * (u ^ z) ^ b ^ pairLabel (A.enumeration (A.fibre j a).val).val c.val) hY hζ')

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceJointShortRows
