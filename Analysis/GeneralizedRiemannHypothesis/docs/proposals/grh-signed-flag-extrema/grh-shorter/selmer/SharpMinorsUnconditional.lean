/-
Standalone replay for ProveIt 82d756a44de7a44a0a1a14ce974856bad9a1a835.
Adapted from the Apache-2.0 GRH project, copyright 2026 Anthropic, PBC.
This file reproves both imported determinant estimates before using them.
The section SharpMinorReplay derives nonsingular matrix diagonalization from
Mathlib's PID basis theorem to eliminate the full project's import closure.
-/
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

noncomputable section
namespace SharpMinorReplay
open Matrix Module LinearMap Submodule LinearEquiv
open scoped Matrix
variable {O k : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Fintype k] [DecidableEq k]

private def matrixOfEquiv (e : (k → O) ≃ₗ[O] (k → O)) : GL k O :=
  Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e)

omit [IsDomain O] [IsDiscreteValuationRing O] in
private theorem matrixOfEquiv_mulVec (e : (k → O) ≃ₗ[O] (k → O)) (x : k → O) :
    (matrixOfEquiv e).val *ᵥ x = e x := by
  have h := Matrix.GeneralLinearGroup.toLin.apply_symm_apply (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
  exact congrArg (fun v : LinearMap.GeneralLinearGroup O (k → O) ↦ v.val x) h

theorem exists_diagonal (M : Matrix k k O) (hM : M.det ≠ 0) :
    ∃ (Q P : GL k O) (a : k → O), M = Q.val * diagonal a * P.val := by
  let f := M.toLin'
  have h_inj : Function.Injective f := Matrix.mulVec_injective_of_det_ne_zero hM
  let e := LinearEquiv.ofInjective f h_inj
  obtain ⟨b, a, c, hc⟩ := f.range.exists_smith_normal_form_of_rank_eq (Pi.basisFun O k) e.finrank_eq.symm
  let Q := matrixOfEquiv b.equivFun.symm
  let P := matrixOfEquiv (e.trans c.equivFun)
  refine ⟨Q, P, a, Matrix.ext_iff_mulVec.mpr fun x ↦ ?_⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, matrixOfEquiv_mulVec, matrixOfEquiv_mulVec]
  change f x = _
  rw [Basis.equivFun_symm_apply]
  have h := congrArg f.range.subtype (c.sum_repr (e x))
  simp only [map_sum, _root_.map_smul, Submodule.coe_subtype, hc, smul_smul] at h
  change (∑ i, (c.repr (e x) i * a i) • b i) = f x at h
  simpa [mul_comm, mulVec, dotProduct, diagonal] using h.symm
end SharpMinorReplay

end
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


variable {O n m : Type*} [CommRing O] [Fintype n] [DecidableEq n] [Fintype m] {a : O}
  {A M M' : Type*} [Ring A] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
  (S T : Submodule A M) {T' : Submodule A M'} (f : M →ₗ[A] M')
open Ideal Fintype LinearEquiv
def relLength : ℕ∞ := length A (S ⧸ T.submoduleOf S)

lemma relLength_ker : relLength S f.ker = length A (S.map f) := by
  rw [← f.range_domRestrict S]
  exact (f.domRestrict S).quotKerEquivRange.length_eq

lemma relLength_add_length_inf : relLength S T + length A ↥(S ⊓ T) = length A S := by
  -- Additivity of length in `0 → S ⊓ T → S → S ⧸ T → 0`.
  have h_exact : Function.Exact (inclusion (inf_le_left : S ⊓ T ≤ S)) (T.submoduleOf S).mkQ := by
    rw [exact_iff, ker_mkQ, range_inclusion]
    simp [submoduleOf]
  rw [length_eq_add_of_exact _ _ (inclusion_injective _) (mkQ_surjective _) h_exact, add_comm,
    relLength]

variable {T}
lemma length_le_of_le_map (S : Submodule A M) (h_le : T' ≤ Submodule.map f S) :
    length A T' ≤ length A S :=
  (length_mono h_le).trans (length_le_of_surjective _ (f.submoduleMap_surjective S))

variable [DVR O]
@[simp]
lemma length_quot_span_eq_addVal : length O (QuotSpan a) = addVal O a := Ring.ord_eq_addVal a

lemma addVal_prod (f : m → O) : addVal O (∏ i : m, f i) = ∑ i : m, addVal O (f i) := by
  induction (Finset.univ : Finset m) using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => simp [ih]

lemma length_ker_le_addVal_det (M : Matrix n n O) (p : O) :
    length O (ker (M • 1 : End O (n → QuotSpan p))) ≤ addVal O M.det := by
  -- In Smith normal form `M = Q * diagonal a * P`, with `P` and `Q` invertible, the kernel lies in
  -- the image under `P⁻¹` of the product of the `a i`-torsion submodules of `O ⧸ p`, each of which
  -- is cyclic, so a quotient of `O ⧸ a i`.
  by_cases hM : M.det = 0
  · simp [hM]
  obtain ⟨Q, P, a, rfl⟩ := SharpMinorReplay.exists_diagonal M hM
  have h_cyclic : ∀ i : n, ∃ g : QuotSpan p, torsionBy O (QuotSpan p) (a i) = O ∙ g := fun i ↦
    (IsPrincipal.of_comap _ (span {p}).mkQ_surjective _).1
  choose g hg using h_cyclic
  let ψ : (∀ i : n, QuotSpan (a i)) →ₗ[O] n → QuotSpan p :=
    P⁻¹ • piMap fun i ↦ liftQSpanSingleton _ (toSpanSingleton O _ (g i))
      (show g i ∈ torsionBy O (QuotSpan p) (a i) by simp [hg i])
  have h_ker : ker ((Q.1 * diagonal a * P.1) • 1 : End O (n → QuotSpan p)) ≤ .map ψ ⊤ :=
    fun w hw ↦ by
      -- Cancelling `Q` shows that `a i` kills the coordinate `i` of `P • w`.
      have h_coord : ∀ i : n, ∃ t : O, t • g i = (P.1 • w) i := by
        simpa [mul_smul, funext_iff, diagonal, ← mem_torsionBy_iff, Submodule.mem_span_singleton,
          hg] using hw
      choose t ht using h_coord
      exact ⟨fun i ↦ mkQ _ (t i), mem_top, ((smul_eq_iff_eq_inv_smul P).1 (funext ht).symm).symm⟩
  calc length O (ker ((Q.1 * diagonal a * P.1) • 1 : End O (n → QuotSpan p)))
    _ ≤ length O (⊤ : Submodule O (∀ i : n, QuotSpan (a i))) := length_le_of_le_map _ ⊤ h_ker
    _ = addVal O (∏ i : n, a i) := by simp [addVal_prod]
    -- `det M = det Q * (∏ i, a i) * det P`, so its valuation is no smaller than that of the
    -- product.
    _ ≤ addVal O (Q.1 * diagonal a * P.1).det := by simp [le_add_right]
lemma exists_matrix_addVal_det_le_length (L : Submodule O (n → O)) (ha : a ≠ 0)
    (h_smul : ∀ v : n → O, a • v ∈ L) :
    ∃ M : Matrix n n O, ∃ S : Submodule O (n → QuotSpan a),
      -- (a) the rows of `M` lie in `L`
      (∀ i : n, M i ∈ L) ∧
      -- (b) `L` is the orthogonal of `S`
      (∀ v : n → O, v ∈ L ↔ ∀ w ∈ S, ∑ j : n, v j • w j = 0) ∧
      -- (c) the determinant bound
      addVal O (det M) ≤ length O S := by
  -- `L` is free of full rank, so it is the column span of a matrix `M`, and `N * M = a • 1` for
  -- some `N`. Take the matrix `Mᵀ`, and for `S` the image of `Nᵀ` on `n → O ⧸ a`.
  let g : (n → O) →ₗ[O] L := (lsmul O _ a).codRestrict L h_smul
  have hg : Function.Injective g := (lsmul_injective ha).codRestrict h_smul
  have b : (n → O) ≃ₗ[O] L :=
    ofFinrankEq _ _ (L.finrank_le.antisymm' (g.finrank_le_finrank_of_injective hg))
  obtain ⟨M, N, rfl, hNM⟩ : ∃ M N : Matrix n n O, L = M.toLin'.range ∧ N * M = a • 1 := by
    refine ⟨(L.subtype ∘ₗ b).toMatrix', (b.symm ∘ₗ g).toMatrix', by simp [LinearMap.range_comp],
      ext_iff_mulVec.2 fun v ↦ ?_⟩
    -- `g` is multiplication by `a`, with values in `L`.
    have hgb : g (b v : n → O) = a • b v := rfl
    simpa [← toLin'_apply, symm_apply_eq] using hgb
  have hN : N.det ≠ 0 := fun h_zero ↦ by simpa [h_zero, ha, eq_comm] using congrArg det hNM
  let Nt : End O (n → QuotSpan a) := Nᵀ • 1
  have h_pair (v : n → O) (x : n → QuotSpan a) :
      ∑ j, v j • Nt x j = ∑ i, (N *ᵥ v) i • x i := by
    simpa [Nt, mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul, mul_comm] using
      Finset.sum_comm
  have h_orth (v : n → O) : v ∈ M.toLin'.range ↔
      ∀ w ∈ Submodule.map Nt ⊤, ∑ j : n, v j • w j = 0 := by
    constructor
    · -- For `v = M *ᵥ t` we get `N *ᵥ v = a • t`, which pairs to zero modulo `a`.
      rintro ⟨t, rfl⟩ _ ⟨x, -, rfl⟩
      simp [h_pair, hNM, smul_mulVec, smul_quot_eq_zero_of_dvd]
    · -- Conversely `a` divides `N *ᵥ v`, say `N *ᵥ v = a • t = N *ᵥ M *ᵥ t`, and `N` is injective.
      intro hv
      have h_dvd : ∀ i : n, a ∣ (N *ᵥ v) i := fun i ↦ by
        have h_sum : ∑ j, (N *ᵥ v) j • (Pi.single i 1 : n → QuotSpan a) j = 0 :=
          (h_pair v _).symm.trans (hv _ (Submodule.mem_map_of_mem mem_top))
        simpa [← Ideal.Quotient.eq_zero_iff_dvd, Algebra.smul_def, Pi.single_apply] using h_sum
      choose t ht using h_dvd
      have h_eq : N *ᵥ (M *ᵥ t) = N *ᵥ v := by simp [funext_iff, ht, hNM, smul_mulVec]
      exact ⟨t, mulVec_injective_of_det_ne_zero hN h_eq⟩
  -- Split the length of `n → O ⧸ a` into image and kernel of `Nᵀ`, then cancel the valuation
  -- of `det N`, which is finite.
  have h_add : addVal O (det Mᵀ) + addVal O N.det ≤
      length O (Submodule.map Nt ⊤) + addVal O N.det :=
    calc addVal O (det Mᵀ) + addVal O N.det = addVal O (det (N * M)) := by simp [add_comm]
      _ = length O (⊤ : Submodule O (n → QuotSpan a)) := by simp [hNM]
      _ = relLength ⊤ Nt.ker + length O ↥(⊤ ⊓ Nt.ker) := (relLength_add_length_inf ⊤ Nt.ker).symm
      _ ≤ length O (Submodule.map Nt ⊤) + addVal O N.det := by
        grw [relLength_ker, length_mono inf_le_right, length_ker_le_addVal_det, det_transpose]
  have h_rows (i : n) : Mᵀ i ∈ M.toLin'.range := ⟨Pi.single i 1, M.mulVec_single_one i⟩
  have h_val : addVal O N.det ≠ ⊤ := mt addVal_eq_top_iff.1 hN
  exact ⟨Mᵀ, Submodule.map Nt ⊤, h_rows, h_orth, (ENat.add_le_add_iff_right h_val).1 h_add⟩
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
  exact isLeast_kernel_from_rows _ ha

end New.Selmer

end

#check @New.Selmer.isLeast_length_matrixKernel
#print axioms New.length_ker_le_addVal_det
#print axioms New.exists_matrix_addVal_det_le_length
#print axioms New.Selmer.isLeast_length_matrixKernel
