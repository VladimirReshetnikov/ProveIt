import OrderedNodes
import FlagIndependence
import Mathlib.Data.Matrix.Block

/-! Complex Gram matrices on the moving block, and extension by a common
summand for the isometric embedding and its weighted compression. -/

noncomputable section
open Finset Polynomial Matrix
namespace StationaryQuadrature

variable {L m d : ℕ} (z : Fin L ⊕ Fin m → ℝ)

def evalMatrix {J : Type*} (p : J → ℝ[X]) : Matrix (Fin L) J ℂ :=
  fun i j ↦ (ev z (p j) (.inl i) : ℂ)

def alternatingDiag (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun i ↦ (-1 : ℂ)^i.val

private theorem gram_entry {J K : Type*} (p : J → ℝ[X]) (q : K → ℝ[X])
    (w : Fin L → ℝ) (j : J) (k : K) :
    ((evalMatrix z p)ᴴ * diagonal (fun i ↦ (w i : ℂ)) * evalMatrix z q) j k =
      (leftGram z w (p j) (q k) : ℂ) := by
  rw [Matrix.mul_apply]
  simp [Matrix.mul_diagonal, Matrix.conjTranspose_apply, evalMatrix, leftGram, mul_assoc,
    mul_left_comm]

variable (x : Fin L → ℝ) (y : Fin m → ℝ)

theorem moving_matrices (hL : L = m+2*d+1) (hx : StrictAnti x) (hy : StrictMono y)
    (hxy : ∀ i j, x i < y j) :
    let z := Sum.elim x y
    let A := evalMatrix z (fun a : Fin (d+1) ↦ flagColumn z a.val)
    let B := evalMatrix z (smallColumn z)
    (∀ a b, (Aᴴ * alternatingDiag L * A) a b =
       if a.val = d ∧ b.val = d then (-1 : ℂ)^m else 0) ∧
    Aᴴ * alternatingDiag L * B = 0 ∧
    Bᴴ * alternatingDiag L * B = alternatingDiag m ∧
    Bᴴ * alternatingDiag L * diagonal (fun i ↦ (x i : ℂ)) * B =
      alternatingDiag m * diagonal (fun j ↦ (y j : ℂ)) := by
  let z := Sum.elim x y
  have hz : Function.Injective z := hx.injective.sumElim hy.injective (fun i j ↦ (hxy i j).ne)
  obtain ⟨hl,hr⟩ := ordered_signs x y hx hy hxy
  obtain ⟨hvv,hve,hee,hxe⟩ := stationary_blocks z hz (d := d) (by simp; omega)
    (by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) hl hr
  have entry {J K : Type} (p : J → ℝ[X]) (q : K → ℝ[X]) (j : J) (k : K) :
      ((evalMatrix z p)ᴴ * alternatingDiag L * evalMatrix z q) j k =
        (leftGram z (fun i ↦ (-1 : ℝ)^i.val) (p j) (q k) : ℂ) := by
    simpa only [alternatingDiag, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
      using gram_entry z p q (fun i ↦ (-1 : ℝ)^i.val) j k
  have timesX : diagonal (fun i ↦ (x i : ℂ)) * evalMatrix z (smallColumn z) =
      evalMatrix z (fun k ↦ X * smallColumn z k) := by
    ext i k
    simp [diagonal_mul, evalMatrix, ev, z, mul_div_assoc]
  change (∀ a b : Fin (d+1), ((evalMatrix z (fun a : Fin (d+1) ↦ flagColumn z a.val))ᴴ *
    alternatingDiag L * evalMatrix z (fun a : Fin (d+1) ↦ flagColumn z a.val)) a b = _) ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    rw [entry, hvv]
    split_ifs <;> simp
  · ext a j
    rw [entry, hve]
    simp
  · ext j k
    rw [entry, hee]
    by_cases h : j = k <;> simp [alternatingDiag, h]
  · rw [Matrix.mul_assoc _ (diagonal _) _, timesX]
    ext j k
    rw [entry, hxe]
    by_cases h : j = k
    · subst k
      simp [alternatingDiag, z]
    · simp [alternatingDiag, h]

/-- The common summand is arbitrary and the change of basis is the identity on it.
The second equality includes the target signature in the indefinite adjoint. -/
theorem extend_embedding {S : Type*} [Fintype S] [DecidableEq S]
    (hL : L = m+2*d+1) (hx : StrictAnti x) (hy : StrictMono y)
    (hxy : ∀ i j, x i < y j) :
    let B := evalMatrix (Sum.elim x y) (smallColumn (Sum.elim x y))
    let I₀ := fromBlocks (1 : Matrix S S ℂ) 0 0 B
    let J₁ := fromBlocks (1 : Matrix S S ℂ) 0 0 (alternatingDiag L)
    let J₂ := fromBlocks (1 : Matrix S S ℂ) 0 0 (alternatingDiag m)
    let T₁ := fromBlocks (0 : Matrix S S ℂ) 0 0 (diagonal (fun i ↦ (x i : ℂ)))
    let T₂ := fromBlocks (0 : Matrix S S ℂ) 0 0 (diagonal (fun j ↦ (y j : ℂ)))
    I₀ᴴ * J₁ * I₀ = J₂ ∧ J₂ * (I₀ᴴ * J₁ * T₁ * I₀) = T₂ := by
  have hh := moving_matrices x y hL hx hy hxy
  dsimp only at hh ⊢
  obtain ⟨_, _, hi, ht⟩ := hh
  have hinv : alternatingDiag m * alternatingDiag m = 1 := by
    simp [alternatingDiag, diagonal_mul_diagonal, ← mul_pow, diagonal_one]
  simp [fromBlocks_conjTranspose, fromBlocks_multiply, hi, ht, ← Matrix.mul_assoc, hinv]

/-- Extend a column family by zero on an arbitrary common block. -/
def padFlag {S N K : Type*} (A : Matrix N K ℂ) : Matrix (S ⊕ N) K ℂ :=
  fun i j ↦ Sum.elim (fun _ ↦ 0) (fun k ↦ A k j) i

private theorem block_mul_pad {S N K Q : Type*} [Fintype S] [Fintype N]
    (C : Matrix S S ℂ) (J : Matrix N K ℂ) [Fintype K] (A : Matrix K Q ℂ) :
    fromBlocks C 0 0 J * padFlag A = padFlag (J * A) := by
  ext (i | i) j <;> simp [padFlag, Matrix.mul_apply, Fintype.sum_sum_type]

private theorem pad_gram {S N K Q : Type*} [Fintype S] [Fintype N]
    (A : Matrix N K ℂ) (B : Matrix N Q ℂ) :
    (padFlag (S := S) A)ᴴ * padFlag B = Aᴴ * B := by
  ext i j
  simp [padFlag, Matrix.mul_apply, Fintype.sum_sum_type, conjTranspose_apply]

/-- Full flag identities with a common summand: independence, Gram matrix,
orthogonality, and the diagonal shift of the first d columns. -/
theorem extend_flag {S : Type*} [Fintype S] [DecidableEq S]
    (hL : L = m+2*d+1) (hx : StrictAnti x) (hy : StrictMono y)
    (hxy : ∀ i j, x i < y j) :
    let z := Sum.elim x y
    let A := evalMatrix z (fun a : Fin (d+1) ↦ flagColumn z a.val)
    let B := evalMatrix z (smallColumn z)
    let V := padFlag (S := S) A
    let I₀ := fromBlocks (1 : Matrix S S ℂ) 0 0 B
    let J := fromBlocks (1 : Matrix S S ℂ) 0 0 (alternatingDiag L)
    let T := fromBlocks (0 : Matrix S S ℂ) 0 0 (diagonal (fun i ↦ (x i : ℂ)))
    LinearIndependent ℂ V.col ∧
    (∀ a b, (Vᴴ * J * V) a b = if a.val = d ∧ b.val = d then (-1 : ℂ)^m else 0) ∧
    I₀ᴴ * J * V = 0 ∧
    T * (V.submatrix id Fin.castSucc) = V.submatrix id Fin.succ := by
  let z := Sum.elim x y
  have hz : Function.Injective z := hx.injective.sumElim hy.injective (fun i j ↦ (hxy i j).ne)
  have hh := moving_matrices x y hL hx hy hxy
  dsimp only at hh ⊢
  obtain ⟨hgram, hort, _, _⟩ := hh
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact flag_independent z Sum.inr _ (fun _ _ ↦ rfl) hz (by omega)
  · intro a b
    rw [Matrix.mul_assoc, block_mul_pad, pad_gram, ← Matrix.mul_assoc, hgram]
  · have ht := congrArg (fun M ↦ Mᴴ) hort
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at ht
    have hj : (alternatingDiag L)ᴴ = alternatingDiag L := by
      ext i j
      by_cases h : i=j <;> simp [alternatingDiag, h, conjTranspose_apply, Ne.symm]
    rw [hj] at ht
    rw [Matrix.mul_assoc, block_mul_pad, fromBlocks_conjTranspose]
    simp only [conjTranspose_zero, conjTranspose_one]
    rw [block_mul_pad, ht]
    ext (i | i) j <;> rfl
  · ext (i | i) a
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, padFlag]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, padFlag, diagonal_apply,
        evalMatrix, ← flag_shift]

end StationaryQuadrature
