import VacuumCoordinates

/-! A finite translated Weil column, expressed with algebraic operators.
Every input is a group law, a one-vector normalization, a lattice index,
or orthogonality of the translates of the original vacuum. -/

namespace VacuumCoordinates
open scoped BigOperators ComplexConjugate

variable {E A I : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup A]
  [Fintype I] [DecidableEq I]

section Column

variable (B : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ) (e u : E)
  (H : A → E →ₗ[ℂ] E) (r : I → A) (a : ℂ)

omit [AddCommGroup A] in
/-- Any choice of representatives works. The proof needs pairwise
orthogonality and the exact cardinality, with no completeness hypothesis. -/
theorem moved_vacuum
    (hermitian : ∀ x y, B x y = conj (B y x))
    (definite : ∀ x, B x x = 0 → x = 0)
    (isometry : ∀ t x y, B (H t x) (H t y) = B x y)
    (vacUnit : B e e = 1) (movedUnit : B u u = 1)
    (offDiag : ∀ i j : I, i ≠ j → B (H (r i) e) (H (r j) e) = 0)
    (fixes : ∀ i, H (r i) u = u) (amplitude : B e u = a)
    (count : (Fintype.card I : ℂ) * (conj a * a) = 1) :
    u = a • ∑ i, H (r i) e := by
  apply saturated_column B hermitian definite _ _ _ _ movedUnit _ count
  · intro i j
    by_cases h : i = j
    · subst j; simp [isometry, vacUnit]
    · simp [offDiag i j h, h]
  · intro i
    calc B (H (r i) e) u = B (H (r i) e) (H (r i) u) := by rw [fixes]
         _ = a := (isometry _ _ _).trans amplitude

omit [DecidableEq I] in
/-- Entry of a translated column when the output class is absent. -/
theorem coefficient_off_support (K : AddSubgroup A)
    (phase : A → A → ℂ) (law : ∀ x y f, H x (H y f) = phase x y • H (x + y) f)
    (off : ∀ x y, y - x ∉ K → B (H x e) (H y e) = 0)
    (column : u = a • ∑ i, H (r i) e) (b t : A)
    (absent : ∀ i, t + r i - b ∉ K) :
    B (H b e) (H t u) = 0 := by
  simp [column, map_sum, law, off _ _ (absent _)]

omit [DecidableEq I] in
/-- The exact phase of a present entry. Here b = t + r i + l,
where l is in the standard lattice and H l fixes e. -/
theorem coefficient_on_support (K : AddSubgroup A)
    (phase : A → A → ℂ) (law : ∀ x y f, H x (H y f) = phase x y • H (x + y) f)
    (off : ∀ x y, y - x ∉ K → B (H x e) (H y e) = 0)
    (unit : ∀ b, B (H b e) (H b e) = 1) (column : u = a • ∑ i, H (r i) e)
    (b t l : A) (i : I) (hl : H l e = e) (hb : t + r i + l = b)
    (unique : ∀ j, j ≠ i → t + r j - b ∉ K) :
    B (H b e) (H t u) = a * phase t (r i) * phase (t + r i) l := by
  have he : H (t + r i) e = phase (t + r i) l • H b e := by
    calc _ = H (t + r i) (H l e) := by rw [hl]
         _ = _ := by rw [law, hb]
  simp only [column, map_smul, map_sum, law, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp [he, unit, mul_assoc]
  · intro j _ hj
    simp [off _ _ (unique j hj)]
  · simp

/-- Rescaling the arguments of a column by a lattice-preserving additive
automorphism gives the unit-transport law. No quotient permutation is required. -/
theorem rescaled_column_transport (L M : AddSubgroup A) (scale : A ≃+ A)
    (preservesL : ∀ x, scale x ∈ L ↔ x ∈ L) (preservesM : ∀ x ∈ M, scale x ∈ M)
    (hermitian : ∀ x y, B x y = conj (B y x))
    (definite : ∀ x, B x x = 0 → x = 0)
    (isometry : ∀ t x y, B (H t x) (H t y) = B x y)
    (vacUnit : B e e = 1) (movedUnit : B u u = 1)
    (off : ∀ x y, x - y ∉ L → B (H x e) (H y e) = 0)
    (fixes : ∀ x ∈ M, H x u = u) (amplitude : B e u = a)
    (count : (Fintype.card I : ℂ) * (conj a * a) = 1)
    (inside : ∀ i, r i ∈ M) (distinct : ∀ i j, i ≠ j → r i - r j ∉ L)
    (σ : ℂ →+* ℂ) (S : E →ₛₗ[σ] E) (c : ℂ) (ha : a ≠ 0)
    (transport : ∀ x, S (H x e) = c • H (scale x) e) :
    S u = ((σ a / a) * c) • u := by
  have col (w : I → A) (hw : ∀ i, w i ∈ M)
      (hd : ∀ i j, i ≠ j → w i - w j ∉ L) :
      u = a • ∑ i, H (w i) e :=
    moved_vacuum B e u H w a hermitian definite isometry vacUnit movedUnit
      (fun i j hij ↦ off _ _ (hd i j hij)) (fun i ↦ fixes _ (hw i)) amplitude count
  apply transport_two_columns σ S (fun i ↦ H (r i) e)
    (fun i ↦ H (scale (r i)) e) u a c ha (col r inside distinct) _ (fun i ↦ transport _)
  apply col (fun i ↦ scale (r i)) (fun i ↦ preservesM _ (inside i))
  intro i j hij
  rw [← map_sub]
  exact fun h ↦ distinct i j hij ((preservesL _).mp h)

end Column
#print axioms rescaled_column_transport
#print axioms moved_vacuum
#print axioms coefficient_off_support
#print axioms coefficient_on_support
end VacuumCoordinates
