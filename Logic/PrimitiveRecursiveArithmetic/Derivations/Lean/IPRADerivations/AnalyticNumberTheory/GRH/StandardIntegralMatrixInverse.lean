import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# Integral coordinate extraction from ring-independent rows

If the rows of an integer matrix stay independent over every
commutative coefficient ring, the matrix has an integer right inverse.
Test independence in the square-zero extension by the additive
quotient of the integer column module. The residues of the coordinate
vectors provide a row relation, so each coordinate vector is already
an integer combination of the original columns.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardIntegralMatrixInverse

open scoped BigOperators

private def unopInt : ℤᵐᵒᵖ →+* ℤ :=
  { toFun := MulOpposite.unop
    map_one' := rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => mul_comm _ _ }

local instance oppositeIntModule (Q : Type) [AddCommGroup Q] : Module ℤᵐᵒᵖ Q :=
  Module.compHom Q unopInt

local instance centralInt (Q : Type) [AddCommGroup Q] : IsCentralScalar ℤ Q :=
  ⟨fun _ _ => rfl⟩

set_option maxHeartbeats 140000 in
theorem exists_integer_right_inverse {r c : ℕ} (B : Matrix (Fin r) (Fin c) ℤ)
    (h : ∀ (R : Type) [CommRing R],
      LinearIndependent R (fun (i : Fin r) (j : Fin c) => (B i j : R))) :
    ∃ U : Matrix (Fin c) (Fin r) ℤ, B * U = 1 := by
  classical
  let C := LinearMap.range B.mulVecLin
  let Q := (Fin r → ℤ) ⧸ C
  letI qGroup : AddCommGroup Q := inferInstanceAs (AddCommGroup ((Fin r → ℤ) ⧸ C))
  letI qModule : Module ℤ Q := inferInstanceAs (Module ℤ ((Fin r → ℤ) ⧸ C))
  letI qRight : Module ℤᵐᵒᵖ Q := @oppositeIntModule Q qGroup
  letI qCentral : IsCentralScalar ℤ Q := @centralInt Q qGroup
  let R := TrivSqZeroExt ℤ Q
  letI : CommRing R := @TrivSqZeroExt.commRing ℤ Q _ qGroup qModule qRight qCentral
  let coord (i : Fin r) : Fin r → ℤ := Pi.single i 1
  let coeff (i : Fin r) : R := TrivSqZeroExt.inr (C.mkQ (coord i))
  have rel : ∑ i, coeff i • (fun j : Fin c => (B i j : R)) = 0 := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have column : ∑ i, B i j • coord i = B.col j := by
      funext i
      simp [coord, Pi.single_apply, Matrix.col]
    have belongs : B.col j ∈ C :=
      ⟨Pi.single j 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]⟩
    have vanished : C.mkQ (B.col j) = 0 := by
      simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using belongs
    calc
      ∑ i, coeff i * (B i j : R) =
          ∑ i, TrivSqZeroExt.inr (C.mkQ (B i j • coord i)) := by
        apply Finset.sum_congr rfl
        intro i _
        change TrivSqZeroExt.inr (C.mkQ (coord i)) *
            TrivSqZeroExt.inl (B i j) =
          (TrivSqZeroExt.inr (C.mkQ (B i j • coord i)) : TrivSqZeroExt ℤ Q)
        calc
          _ = TrivSqZeroExt.inl (B i j) * TrivSqZeroExt.inr (C.mkQ (coord i)) := mul_comm _ _
          _ = TrivSqZeroExt.inr (B i j • C.mkQ (coord i)) :=
            TrivSqZeroExt.inl_mul_inr (B i j) (C.mkQ (coord i))
          _ = _ := congrArg TrivSqZeroExt.inr ((C.mkQ.map_smul (B i j) (coord i)).symm)
      _ = TrivSqZeroExt.inr (C.mkQ (B.col j)) := by
        rw [← TrivSqZeroExt.inr_sum, ← map_sum, column]
      _ = 0 := by rw [vanished, TrivSqZeroExt.inr_zero]
  have hz (i : Fin r) : coeff i = 0 := (Fintype.linearIndependent_iff.mp (h R)) coeff rel i
  have solve (i : Fin r) : coord i ∈ C := by
    have qi : C.mkQ (coord i) = 0 :=
      congrArg (TrivSqZeroExt.snd : R → Q) (hz i)
    simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using qi
  change ∀ i, ∃ u, B.mulVecLin u = coord i at solve
  choose u hu using solve
  refine ⟨fun j i => u i j, ?_⟩
  ext i k
  simpa [coord, Matrix.mulVecLin_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun (hu k) i

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardIntegralMatrixInverse
