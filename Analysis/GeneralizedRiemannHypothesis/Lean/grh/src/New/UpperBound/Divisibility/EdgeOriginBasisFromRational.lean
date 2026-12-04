import New.UpperBound.Divisibility.HeckeEdges

/-!
# Recover both original origin letters from the rational edge factor
-/

noncomputable section

namespace New.Columns

open Gf Matrix NumberField

set_option autoImplicit false
set_option maxHeartbeats 430000

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {k p r : ℕ} [Fact p.Prime] {l : FinPlace E} {hl : l.IsSplit}
  {K : Subgroup (Gf E n)}

/-- The origin basis change itself is already determined by the
same rational edge factor that is used in the off-orbit Schur
matrix, the parahoric representative and the split scaling. -/
theorem HeckeEdges.originBasisChange_eq_rational (C : HeckeEdges k p r K hl)
    (x : StdClasses K) (b : ParahoricCosets (valuationRingAt l) k r) :
    latticeGL C.numbering l (C.originBasisChange (x,b)) =
      (C.rationalPart (x,b)).val⁻¹ * latticeGL C.numbering l b.out * blockScaling E C.numbering p r := by
  rw [C.rationalPart_inv, map_inv]
  simp [mul_assoc]

/-- The even origin letter is read from the conjugate transpose of
the exact rational matrix. The odd letter before transposing is
read from the same rational matrix and the inverse split scaling. -/
theorem HeckeEdges.originBasisChange_entries_eq_rational (C : HeckeEdges k p r K hl)
    (x : StdClasses K) (b : ParahoricCosets (valuationRingAt l) k r) (i j : Fin k) :
    let q := C.numbering
    let γ := C.rationalPart (x,b)
    let β := latticeGL q l b.out
    let d := blockScaling E q p r
    ((C.originBasisChange (x,b)).val i j : E) =
        (γ.val.valᴴ * β.val * d.val) (q.symm i) (q.symm j) ∧
      (((C.originBasisChange (x,b))⁻¹).val i j : E) =
        (d⁻¹.val * β⁻¹.val * γ.val.val) (q.symm i) (q.symm j) := by
  dsimp only
  have h := C.originBasisChange_eq_rational x b
  have hInv : latticeGL C.numbering l (C.originBasisChange (x,b))⁻¹ =
      (blockScaling E C.numbering p r)⁻¹ * (latticeGL C.numbering l b.out)⁻¹ *
        (C.rationalPart (x,b)).val := by
    rw [map_inv, h, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv]
    simp [mul_assoc]
  let eval (g : GL n E) : E := g.val (C.numbering.symm i) (C.numbering.symm j)
  have hUnit : (C.rationalPart (x,b)).val⁻¹.val = (C.rationalPart (x,b)).val.valᴴ :=
    U.inv_val_eq_conjTranspose (C.rationalPart (x,b))
  constructor
  · simpa only [eval, latticeGL_apply, Equiv.apply_symm_apply, Units.val_mul, hUnit] using congrArg eval h
  · simpa only [eval, latticeGL_apply, Equiv.apply_symm_apply, Units.val_mul] using congrArg eval hInv

end New.Columns

end
