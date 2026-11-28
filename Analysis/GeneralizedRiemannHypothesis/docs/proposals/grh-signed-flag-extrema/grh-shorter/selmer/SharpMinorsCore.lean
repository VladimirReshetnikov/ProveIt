import Mathlib.RingTheory.Length
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

noncomputable section
namespace New
open Matrix Module Submodule IsDiscreteValuationRing LinearMap Matrix.Module
class DVR (O : Type*) [CommRing O] extends IsDomain O, IsDiscreteValuationRing O
abbrev QuotSpan {O : Type*} [CommRing O] (a : O) := O ⧸ Ideal.span {a}
variable {O : Type*} [CommRing O] {a p : O}
lemma smul_quot_eq_zero_of_dvd (h_dvd : a ∣ p) (b : QuotSpan a) : p • b = 0 := by
  simp [Algebra.smul_def, (Ideal.Quotient.eq_zero_iff_dvd a p).2 h_dvd]

variable {A M : Type*} [Ring A] [AddCommGroup M] [Module A M] {S T : Submodule A M}
lemma length_mono (h_le : S ≤ T) : length A S ≤ length A T := by
  grw [length_submodule, length_submodule, h_le]

end New
end


/-!
# Maximal minors and lengths

Let `A` be a matrix over a discrete valuation ring `O` and let `a ≠ 0`. The length of the kernel of
`A` on `(O / a) ^ k` is the least valuation of a maximal minor of the matrix formed by the rows of
`A` and of `a • 1`. Every square row selection bounds the kernel length from above. The certificate of
`New.exists_matrix_addVal_det_le_length` and determinant multilinearity give the reverse bound.

* `New.Selmer.maximalMinors`, `New.Selmer.matrixKernel`: the minors and the kernel.
* `New.Selmer.isLeast_length_matrixKernel`: the statement for a matrix over a commutative ring `Λ`
  and a ring homomorphism `ev : Λ →+* O` with `ev a ≠ 0`.

Notions from other files:

* `New.QuotSpan a`: the quotient ring `O / a O`.
* `New.intGL k R`: the invertible matrices that, with their inverses, have entries in the subring
  `R`. The Smith normal form is stated for these, and here `R` is all of `O`.

## Relation to the literature

Known result: Length of a matrix kernel modulo `a` over a discrete valuation ring via maximal
minors. A consequence of the theorem on elementary divisors.
-/

noncomputable section

namespace New.Selmer

open Matrix Module Submodule IsDiscreteValuationRing

variable {Λ O r k : Type*} [CommRing Λ] [CommRing O] [Fintype k] [DecidableEq k]

/-- The minors of size `card k` of the matrix formed by the rows of `A` and of `a • 1`, where `k`
indexes the columns. The family of rows of `A` may be infinite. A choice of rows with a repetition
is allowed; it contributes the minor `0`. -/
def maximalMinors (A : Matrix r k Λ) (a : Λ) : Set Λ :=
  Set.range fun f : k → r ⊕ k ↦ ((A.fromRows (a • 1)).submatrix f id).det

/-- The kernel of `A` on `B ^ k`, for an `O`-module `B`: the vectors `w` such that
`∑ j, A i j • w j = 0` for every row index `i`. -/
def matrixKernel (A : Matrix r k O) (B : Type*) [AddCommGroup B] [Module O B] :
    Submodule O (k → B) :=
  ⨅ i : r, LinearMap.ker (∑ j : k, A i j • LinearMap.proj j : (k → B) →ₗ[O] B)

/-- The submodule of `O ^ k` spanned by the rows of `A` and of `a • 1`. -/
def rowLattice (A : Matrix r k O) (a : O) : Submodule O (k → O) :=
  span O (Set.range (A.fromRows (a • (1 : Matrix k k O))).row)

/-- A ring homomorphism `ev` maps the maximal minors of the rows of `A` and `a • 1` onto those of
the rows of `A.map ev` and `ev a • 1`. -/
lemma image_maximalMinors (A : Matrix r k Λ) (a : Λ) (ev : Λ →+* O) :
    ev '' maximalMinors A a = maximalMinors (A.map ev) (ev a) := by
  have h_map : (A.fromRows (a • (1 : Matrix k k Λ))).map ev = (A.map ev).fromRows (ev a • 1) := by
    ext (i | i) j <;> simp [one_apply, apply_ite ev]
  simp [maximalMinors, ← Set.range_comp, Function.comp_def, ev.map_det, ← h_map, submatrix_map]

omit [DecidableEq k] in
/-- A vector lies in `matrixKernel A B` exactly if every row of `A` sends it to `0`. -/
lemma mem_matrixKernel {A : Matrix r k O} {B : Type*} [AddCommGroup B] [Module O B] {w : k → B} :
    w ∈ matrixKernel A B ↔ ∀ i : r, ∑ j : k, A i j • w j = 0 := by
  simp [matrixKernel]

lemma smul_mem_rowLattice (A : Matrix r k O) (a : O) (v : k → O) : a • v ∈ rowLattice A a := by
  rw [pi_eq_sum_univ' v, Finset.smul_sum]
  refine sum_mem fun j _ ↦ ?_
  rw [smul_comm]
  exact smul_mem _ _ (subset_span ⟨.inr j, by ext i; simp [one_apply, Pi.single_apply, eq_comm]⟩)

variable [DVR O]

omit [DVR O] in
/-- If every row of the square matrix `N` is a combination of the rows of `M`, then `det N` is a
combination of the determinants of choices of rows of `M`, so each common divisor `x` of these
divides it. -/
lemma dvd_det_of_forall_row_mem_span {m : Type*} {M : Matrix m k O} {N : Matrix k k O} {x : O}
    (h_minor : ∀ f : k → m, x ∣ (M.submatrix f id).det)
    (h_row : ∀ i : k, N.row i ∈ span O (Set.range M.row)) : x ∣ N.det := by
  choose c hc using fun i : k ↦ Finsupp.mem_span_range_iff_exists_finsupp.1 (h_row i)
  have h_det : N.det =
      detRowAlternating.toMultilinearMap fun i ↦ ∑ t ∈ (c i).support, c i t • M.row t :=
    congrArg det (funext fun i ↦ (hc i).symm)
  simp only [h_det, MultilinearMap.map_sum_finset, MultilinearMap.map_smul_univ]
  exact Finset.dvd_sum fun f _ ↦ (h_minor f).mul_left _

open Matrix.Module
variable (length_ker_le_addVal_det : ∀ (M : Matrix k k O) (p : O),
  length O (LinearMap.ker (M • 1 : End O (k → QuotSpan p))) ≤ addVal O M.det)
variable (exists_matrix_addVal_det_le_length : ∀ (L : Submodule O (k → O)) {a : O}, a ≠ 0 →
  (∀ v : k → O, a • v ∈ L) →
  ∃ (M : Matrix k k O) (S : Submodule O (k → QuotSpan a)),
    (∀ i : k, M i ∈ L) ∧ (∀ v : k → O, v ∈ L ↔ ∀ w ∈ S, ∑ j : k, v j • w j = 0) ∧
    addVal O M.det ≤ length O S)
include length_ker_le_addVal_det exists_matrix_addVal_det_le_length

/-- Recover the sharp minor bound from the two determinant estimates for a row lattice. -/
theorem isLeast_kernel_from_rows (A : Matrix r k O) {a : O} (ha : a ≠ 0) :
    IsLeast (addVal O '' maximalMinors A a) (length O (matrixKernel A (QuotSpan a))) := by
  let D : Matrix (r ⊕ k) k O := A.fromRows (a • 1)
  let K := matrixKernel A (QuotSpan a)
  let v (f : k → r ⊕ k) := addVal O (D.submatrix f id).det
  have h_lower (f : k → r ⊕ k) : length O K ≤ v f := by
    refine (length_mono ?_).trans (length_ker_le_addVal_det (D.submatrix f id) a)
    intro w hw
    apply funext
    intro i
    change (∑ j, D (f i) j • w j) = 0
    rcases h : f i with s | t
    · exact mem_matrixKernel.mp hw s
    · change (∑ j : k, (a * (1 : Matrix k k O) t j) • w j) = 0
      exact Finset.sum_eq_zero fun j _ ↦ smul_quot_eq_zero_of_dvd (dvd_mul_right a _) (w j)
  obtain ⟨C, S, hC, hS, hdet⟩ := exists_matrix_addVal_det_le_length
    (rowLattice A a) ha (smul_mem_rowLattice A a)
  have hSK : S ≤ K := by
    intro w hw
    exact mem_matrixKernel.mpr fun i ↦
      (hS (A i)).mp (subset_span ⟨Sum.inl i, rfl⟩) w hw
  have : Nonempty (k → r ⊕ k) := ⟨.inr⟩
  let g := Function.argmin v
  have h_dvd : (D.submatrix g id).det ∣ C.det :=
    dvd_det_of_forall_row_mem_span (fun f ↦ addVal_le_iff_dvd.mp (Function.argmin_le v f)) hC
  have h_upper : v g ≤ length O K := (addVal_le_iff_dvd.mpr h_dvd).trans
    (hdet.trans (length_mono hSK))
  exact ⟨⟨(D.submatrix g id).det, ⟨g, rfl⟩, h_upper.antisymm (h_lower g)⟩,
    Set.forall_mem_image.mpr (Set.forall_mem_range.mpr h_lower)⟩

/-- Let `A` be a matrix over `Λ` with columns indexed by `k`, let `ev : Λ →+* O` be a ring
homomorphism to a discrete valuation ring (`[DVR O]`), and let `ev a ≠ 0`. The length of
`matrixKernel (A.map ev) (QuotSpan (ev a))`, the kernel of `A.map ev` on `(O / ev a) ^ k`, is the
least `addVal (ev P)`, where `P` runs over `maximalMinors A a`, the maximal minors of the matrix
formed by the rows of `A` and of `a • 1`. -/
theorem isLeast_length_matrixKernel (A : Matrix r k Λ) (a : Λ) (ev : Λ →+* O) (ha : ev a ≠ 0) :
    IsLeast ((fun P : Λ ↦ addVal O (ev P)) '' maximalMinors A a)
      (length O (matrixKernel (A.map ev) (QuotSpan (ev a)))) := by
  rw [← Set.image_image (addVal O) ev, image_maximalMinors]
  exact isLeast_kernel_from_rows length_ker_le_addVal_det exists_matrix_addVal_det_le_length _ ha

end New.Selmer

end

#print axioms New.Selmer.isLeast_length_matrixKernel
