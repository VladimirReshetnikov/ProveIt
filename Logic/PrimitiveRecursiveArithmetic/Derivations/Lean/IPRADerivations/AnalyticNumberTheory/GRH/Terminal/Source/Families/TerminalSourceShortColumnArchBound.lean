import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceJointShortColumn
import Mathlib.Analysis.Normed.Field.Basic

/-!
# A coordinate bound for the actual short-column code

Bound the determinants of the transformed-array minors and the independent
source twists. The bound applies to the same finite-field code under the
specified archimedean embedding. The assumptions are the original bounds
on the embedded short-basis matrices.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceShortColumnArchBound

open_ipra exports
open TerminalFiniteAlgebraEmbedding (readBasisVector basisProductVector)
open TerminalFiniteRationalAlgebra (rationalBasisImages rationalBasisTable rationalBasisVector)
open TerminalRationalAlgebraDeterminant (rationalDeterminantProduct)
open TerminalSourceDiagram (PrefixDiagram Assignment pairLabel)
open TerminalSourceDiagramProducts (PrefixFilling)
open TerminalSourceJointField (jointField jointBasis jointWeightEmbedding jointRoot)
open TerminalSourceJointShortColumn (read_joint_source_short_column)
open TerminalSourceRationalShortRows (shortBasisRows shortUnitArray)
open TerminalSourceShortMinorProducts (shortMinorProduct)

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {K : Type*} [NormedField K]

private theorem norm_det_le_of_entries {s : ℕ} (A : Matrix (Fin s) (Fin s) K)
    (C : ℝ) (h : ∀ i j, ‖A i j‖ ≤ C) :
    ‖A.det‖ ≤ (s.factorial : ℝ) * C ^ s := by
  classical
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin s), C ^ s := by
      apply Finset.sum_le_sum
      intro σ _
      have signNorm : ‖(((Equiv.Perm.sign σ : ℤ) : K))‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
      rw [Units.smul_def, zsmul_eq_mul, norm_mul, signNorm, _root_.one_mul, norm_prod]
      have bound : (∏ j : Fin s, ‖A (σ j) j‖) ≤ ∏ _ : Fin s, C :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => h (σ j) j
      simpa using bound
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

private theorem short_root_norm (w : K) (M : ℕ) (hM : 0 < M) (hw : w ^ M = 1) :
    ‖w‖ = 1 := by
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) hM.ne').1
  rw [← norm_pow, hw, norm_one]

variable {Row Colour : Type} {n m d t : ℕ} {colour : Row → Colour} {colourAt : Fin m → Colour}
variable {E : Type*} [Field E] [Algebra ℚ E] [Algebra.IsAlgebraic ℚ E] [Finite Colour] [CharZero K]

/-- An explicit factorial-and-power archimedean budget for a single coded
short-column coordinate. The twist and original minor product keep their
actual dimensions and the same field readback. -/
theorem joint_source_short_column_norm_le
    (A : PrefixDiagram Row Colour n m colour colourAt) (F : PrefixFilling A)
    (B : Module.Basis (Fin d) ℚ E) (ι : Colour → E →ₐ[ℚ] ℂ)
    (ζ : ℂ) (M : ℕ) (hM : 0 < M) (hζ : ζ ^ M = 1)
    (Y : (j : Fin m) → Fin (A.dimensions j) → Fin (A.dimensions j) → E)
    (place : Fin t ≃ Colour) {ranks : Fin t → ℕ}
    (twisted : (i : Fin t) → Matrix (Fin (ranks i)) (Fin (ranks i)) E)
    (f : ℂ →+* K) (b z : ℕ) (R : ℝ) (hR : 0 ≤ R)
    (hY : ∀ j r a, ‖f (ι (colourAt j) (Y j r a))‖ ≤ R)
    (htwist : ∀ i r c, ‖f (ι (place i) (twisted i r c))‖ ≤ R) :
    let L := jointField B ι ζ
    let C := jointBasis B ι ζ M hM hζ
    let D := num (Module.finrank ℚ L)
    let T := rationalBasisTable C
    let U := rationalBasisVector C 1
    let σ := f.toRatAlgHom.comp L.val
    let YC := fun j r a => jointWeightEmbedding B ι ζ (colourAt j) (Y j r a)
    let ZC := fun i => (twisted i).map (jointWeightEmbedding B ι ζ (place i))
    let ζC := jointRoot B ι ζ
    let productCode := shortMinorProduct A F T D U (shortBasisRows A C YC) (shortUnitArray A C ζC b z)
    ‖readBasisVector f (basisProductVector T D (rationalDeterminantProduct C ZC) productCode)
      D Assignment (rationalBasisImages C σ Assignment)‖ ≤
        (∏ i : Fin t, ((ranks i).factorial : ℝ) * R ^ (ranks i)) *
          ∏ j : Fin m, ((A.heights j).factorial : ℝ) * ((A.dimensions j : ℝ) * R) ^ (A.heights j) := by
  intro L C D T U σ YC ZC ζC productCode
  have root : (f ζ) ^ M = 1 := by rw [← map_pow, hζ, map_one]
  have unit := short_root_norm (f ζ) M hM root
  have read := read_joint_source_short_column A F B ι ζ M hM hζ Y place twisted f b z
  rw [read, norm_mul, norm_prod, norm_prod]
  apply mul_le_mul
  · refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
    exact norm_det_le_of_entries ((twisted i).map (fun x => f (ι (place i) x))) R (htwist i)
  · refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
    refine norm_det_le_of_entries _ _ fun r c => ?_
    change ‖∑ a : Fin (A.dimensions j),
      f (ι (colourAt j) (Y j ((A.fibre j).symm (F j r)) a)) *
        (f ζ ^ z) ^ b ^ pairLabel (A.enumeration (A.fibre j a).val).val c.val‖ ≤ _
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin (A.dimensions j), R := by
        apply Finset.sum_le_sum
        intro a _
        rw [norm_mul, norm_pow, norm_pow, unit, one_pow, one_pow, _root_.mul_one]
        exact hY _ _ _
      _ = _ := by simp [nsmul_eq_mul]
  · positivity
  · positivity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceShortColumnArchBound
