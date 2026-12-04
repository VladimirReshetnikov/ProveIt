import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Lib.General.LinearAlgebra.MinorProducts
import New.UpperBound.ElementaryDivisors.AverageOrbitMinorBound

/-! A source projection that detects the full averaging rank already
has a nonzero minor on original orbit columns. -/

namespace New.Average

open Matrix LinearMap Submodule Module

set_option autoImplicit false

/-- Any source row selection with a nonzero basis projection has a
nonzero minor among the original integral orbit generators. -/
theorem exists_orbit_minor_of_projected_basis {k d n : ℕ} {O : Type} [CommRing O]
    (τ : Fin k → ℕ) (ρ : Fin k → ℤ) (t : ℤ)
    (b : Basis (Fin n) O (largeWeightSubmodule O τ ρ t d)) (rows : Fin n → Fin d → Fin k)
    (hR : Matrix.det (Matrix.of (fun i j : Fin n ↦ (b j).val (rows i))) ≠ 0) :
    ∃ cols : Fin n → {j : Fin d → Fin k // t < ∑ l : Fin d, ρ (j l)} × Monomials (Fin k × Fin k) d,
      ((tensorOrbitMinor τ ρ t rows cols).map (Int.castRingHom O)).det ≠ 0 := by
  classical
  let J := {j : Fin d → Fin k // t < ∑ l : Fin d, ρ (j l)} × Monomials (Fin k × Fin k) d
  let N := Fintype.card J
  let order : Fin N ≃ J := (Fintype.equivFin J).symm
  let G : Matrix (Fin d → Fin k) (Fin N) O := fun i j ↦
    (tensorOrbitIncidence τ (order j).1.val (order j).2 i : O)
  have range_G : G.mulVecLin.range = largeWeightSubmodule O τ ρ t d := by
    rw [Matrix.range_mulVecLin, largeWeightSubmodule_eq_span_incidence]
    congr 1
    ext v
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨order j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨order.symm j, ?_⟩⟩
    change (fun i ↦ (tensorOrbitIncidence τ (order (order.symm j)).1.val (order (order.symm j)).2 i : O)) = v
    rw [order.apply_symm_apply]
    exact hj
  have lift_column (j : Fin n) : ∃ x : Fin N → O, G *ᵥ x = (b j).val := by
    have hence : (b j).val ∈ G.mulVecLin.range := by rw [range_G]; exact (b j).property
    exact hence
  choose x hx using lift_column
  let A : Matrix (Fin n) (Fin N) O := fun i j ↦ G (rows i) j
  let X : Matrix (Fin N) (Fin n) O := fun i j ↦ x j i
  have projection : A*X = fun i j : Fin n ↦ (b j).val (rows i) := by
    ext i j
    rw [Matrix.mul_apply]
    exact congrFun (hx j) (rows i)
  by_contra! h
  have hzero : (A*X).det = 0 := by
    rw [New.det_mul_eq_sum_minors]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    let cols : Fin n → J := fun j ↦ order (enumSubset u j)
    have same : A.submatrix _root_.id (enumSubset u) = (tensorOrbitMinor τ ρ t rows cols).map (Int.castRingHom O) := by
      ext i j
      change (tensorOrbitIncidence τ (cols j).1.val (cols j).2 (rows i) : O) =
        (↑(↑(tensorOrbitIncidence τ (cols j).1.val (cols j).2 (rows i)) : ℤ) : O)
      rw [Int.cast_natCast]
    rw [same, h cols, mul_zero]
  apply hR
  exact (congrArg Matrix.det projection).symm.trans hzero

private theorem exists_projected_basis_rows {k d n : ℕ} {O : Type} [CommRing O] [IsDomain O]
    (τ : Fin k → ℕ) (ρ : Fin k → ℤ) (t : ℤ)
    (b : Basis (Fin n) O (largeWeightSubmodule O τ ρ t d)) :
    ∃ rows : Fin n → Fin d → Fin k,
      Matrix.det (Matrix.of (fun i j : Fin n ↦ (b j).val (rows i))) ≠ 0 := by
  classical
  let V := Fin d → Fin k
  let U := largeWeightSubmodule O τ ρ t d
  let K := FractionRing O
  let S := nonZeroDivisors O
  let f : O →+* K := algebraMap O K
  let A : Matrix V (Fin n) O := fun i j ↦ (b j).val i
  let A' := A.map f
  have injective : Function.Injective A.mulVec := Matrix.mulVec_injective_iff.mpr
    (b.linearIndependent.map' U.subtype U.ker_subtype)
  have ker : A'.toLin'.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.2
    intro y hy
    change A' *ᵥ y = 0 at hy
    let D := IsLocalization.commonDenom S Finset.univ y
    let x : Fin n → O := fun i ↦ IsLocalization.integerMultiple S Finset.univ y ⟨i, Finset.mem_univ _⟩
    have scaled : f ∘ x = D • y := funext fun i ↦
      IsLocalization.map_integerMultiple S Finset.univ y ⟨i, Finset.mem_univ _⟩
    have xnull : A *ᵥ x = 0 := by
      ext v
      apply IsFractionRing.injective O K
      change f ((A *ᵥ x) v) = f (0 : O)
      rw [RingHom.map_mulVec, scaled, Matrix.mulVec_smul, hy, smul_zero, Pi.zero_apply, map_zero]
    have xzero : x = 0 := injective (xnull.trans (Matrix.mulVec_zero A).symm)
    have yzero : D • y = 0 := by
      ext i
      have z := congrFun scaled.symm i
      change (D • y) i = f (x i) at z
      rw [xzero, Pi.zero_apply, map_zero] at z
      exact z
    ext i
    refine (IsLocalization.smul_bijective K D).injective ?_
    simpa only [Pi.smul_apply, Pi.zero_apply, smul_zero] using congrFun yzero i
  obtain ⟨L, Lleft⟩ := A'.toLin'.exists_leftInverse_of_injective ker
  let B := LinearMap.toMatrix' L
  have inverse : B*A' = 1 := by
    have h := congrArg LinearMap.toMatrix' Lleft
    simpa only [B, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] using h
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  by_contra! h
  have impossible : (B*A').det = 0 := by
    rw [New.det_mul_eq_sum_minors]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have ha : (A'.submatrix (enumSubset v) _root_.id).det = 0 := by
      have hA : (A.submatrix (enumSubset v) _root_.id).det = 0 := h (enumSubset v)
      change (f.mapMatrix (A.submatrix (enumSubset v) _root_.id)).det = 0
      rw [← f.map_det, hA, map_zero]
    rw [ha, zero_mul]
  rw [inverse, Matrix.det_one] at impossible
  exact one_ne_zero impossible

/-- At the true source basis dimension there is a nonzero selected
integer generator minor, without supplying either row or column indices. -/
theorem exists_full_source_orbit_minor {k d n : ℕ} {O : Type} [CommRing O] [IsDomain O]
    (τ : Fin k → ℕ) (ρ : Fin k → ℤ) (t : ℤ)
    (b : Basis (Fin n) O (largeWeightSubmodule O τ ρ t d)) :
    ∃ (rows : Fin n → Fin d → Fin k)
      (cols : Fin n → {j : Fin d → Fin k // t < ∑ l : Fin d, ρ (j l)} × Monomials (Fin k × Fin k) d),
      (tensorOrbitMinor τ ρ t rows cols).det ≠ 0 := by
  obtain ⟨rows, hrows⟩ := exists_projected_basis_rows τ ρ t b
  obtain ⟨cols, hcols⟩ := exists_orbit_minor_of_projected_basis τ ρ t b rows hrows
  refine ⟨rows, cols, fun h ↦ hcols ?_⟩
  change ((Int.castRingHom O).mapMatrix (tensorOrbitMinor τ ρ t rows cols)).det = 0
  rw [← RingHom.map_det, h, map_zero]

/-- No selected integer generator minor larger than the true source
basis dimension can have a nonzero determinant. -/
theorem source_orbit_minor_det_zero_above_dimension {k d n m : ℕ} {O : Type} [CommRing O] [IsDomain O] [CharZero O]
    (τ : Fin k → ℕ) (ρ : Fin k → ℤ) (t : ℤ)
    (b : Basis (Fin n) O (largeWeightSubmodule O τ ρ t d)) (hsize : n < m)
    (rows : Fin m → Fin d → Fin k)
    (cols : Fin m → {j : Fin d → Fin k // t < ∑ l : Fin d, ρ (j l)} × Monomials (Fin k × Fin k) d) :
    (tensorOrbitMinor τ ρ t rows cols).det = 0 := by
  classical
  let U := largeWeightSubmodule O τ ρ t d
  let G := tensorOrbitMinor τ ρ t rows cols
  let A : Matrix (Fin m) (Fin m) O := G.map (Int.castRingHom O)
  let X (j : Fin m) : U :=
    ⟨fun v ↦ (tensorOrbitIncidence τ (cols j).1.val (cols j).2 v : O), by
      change (fun v ↦ (tensorOrbitIncidence τ (cols j).1.val (cols j).2 v : O)) ∈ largeWeightSubmodule O τ ρ t d
      rw [largeWeightSubmodule_eq_span_incidence]
      exact subset_span ⟨cols j, rfl⟩⟩
  let R : Matrix (Fin m) (Fin n) O := fun i l ↦ (b l).val (rows i)
  let B : Matrix (Fin n) (Fin m) O := fun l j ↦ b.repr (X j) l
  have product : R*B = A := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ l, R i l * b.repr (X j) l) = (↑(↑(tensorOrbitIncidence τ (cols j).1.val (cols j).2 (rows i)) : ℤ) : O)
    rw [Int.cast_natCast]
    have h : (∑ l, b.repr (X j) l • b l : U) = X j := b.sum_repr (X j)
    have same := congrArg (fun x : U ↦ x.val (rows i)) h
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, R,
      mul_comm] using same
  by_contra h
  have hA : A.det ≠ 0 := by
    change ((Int.castRingHom O).mapMatrix G).det ≠ 0
    rw [← RingHom.map_det]
    intro hzero
    exact h (Int.cast_injective (hzero.trans (map_zero (Int.castRingHom O)).symm))
  have top : A.rank = m := by simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hA
  have bound : A.rank ≤ n := by
    rw [← product]
    exact (Matrix.rank_mul_le_left R B).trans (by simpa only [Fintype.card_fin] using Matrix.rank_le_card_width R)
  omega

end New.Average
