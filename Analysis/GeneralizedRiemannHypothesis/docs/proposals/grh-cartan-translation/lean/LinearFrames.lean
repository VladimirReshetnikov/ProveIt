import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Ordered independent frames under a linear change of coordinates. -/
namespace LinearFrames
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {j : ℕ}

abbrev Frame (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (j : ℕ) :=
  {v : Fin j → V // LinearIndependent K v}

private theorem tail_spec (v : Frame K V (j + 1)) :
    LinearIndependent K (Fin.tail v.val) ∧ v.val 0 ∉ Submodule.span K (Set.range (Fin.tail v.val)) :=
  linearIndependent_finCons.mp (by simpa using v.property)

private def tail (v : Frame K V (j + 1)) : Frame K V j := ⟨Fin.tail v.val, (tail_spec v).1⟩

abbrev Split (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (j : ℕ) :=
  Frame K V (j + 1) ⊕ ((Fin j → K) × Frame K V j)

def unpack : Split K V j → V × Frame K V j
  | .inl v => (v.val 0, tail v)
  | .inr (c, v) => (Fintype.linearCombination K v.val c, v)

private theorem coeff_iff {v : Frame K V j} {x : V} :
    (∃ c, Fintype.linearCombination K v.val c = x) ↔ x ∈ Submodule.span K (Set.range v.val) := by
  rw [← Fintype.range_linearCombination, LinearMap.mem_range]

private noncomputable def pack : V × Frame K V j → Split K V j := by
  classical
  exact fun (x, v) =>
    if h : ∃ c, Fintype.linearCombination K v.val c = x then .inr (h.choose, v)
    else .inl ⟨Fin.cons x v.val, v.property.finCons (fun h' => h (coeff_iff.mpr h'))⟩

private theorem unpack_pack : Function.LeftInverse (@unpack K V _ _ _ j) pack := by
  rintro ⟨x, v⟩
  by_cases h : ∃ c, Fintype.linearCombination K v.val c = x
  · simp [pack, unpack, h, h.choose_spec]
  · simp [pack, unpack, h, tail]

private theorem pack_unpack : Function.RightInverse (@unpack K V _ _ _ j) pack := by
  intro z
  rcases z with v | ⟨c, v⟩
  · have h : ¬ ∃ c, Fintype.linearCombination K (tail v).val c = v.val 0 :=
      fun hc => (tail_spec v).2 ((coeff_iff (v := tail v)).mp hc)
    change pack (v.val 0, tail v) = Sum.inl v
    rw [pack, dite_eq_right h]
    congr 1
    exact Subtype.ext (Fin.cons_self_tail _)
  · have h : ∃ b, Fintype.linearCombination K v.val b = Fintype.linearCombination K v.val c :=
      ⟨c, rfl⟩
    have hc : h.choose = c := v.property.fintypeLinearCombination_injective h.choose_spec
    simp [unpack, pack, h, hc]

noncomputable def frameEquiv : (V × Frame K V j) ≃ Split K V j :=
  ⟨pack, unpack, unpack_pack, pack_unpack⟩

def mapFrame (e : V ≃ₗ[K] W) (v : Frame K V j) : Frame K W j :=
  ⟨e ∘ v.val, v.property.map' e.toLinearMap e.ker⟩

def relabel (e : V ≃ₗ[K] W) : Split K V j → Split K W j :=
  Sum.map (mapFrame e) (Prod.map id (mapFrame e))

theorem unpack_natural (e : V ≃ₗ[K] W) (z : Split K V j) :
    unpack (relabel e z) = Prod.map e (mapFrame e) (unpack z) := by
  rcases z with v | ⟨c, v⟩
  · rfl
  · simp [unpack, relabel, mapFrame, Fintype.linearCombination_apply]

/-- Coefficients stay fixed as the group acts on a frame and on the extra vector. -/
theorem frameEquiv_natural (e : V ≃ₗ[K] W) (z : V × Frame K V j) :
    frameEquiv (Prod.map e (mapFrame e) z) = relabel e (frameEquiv z) := by
  apply (frameEquiv (K := K) (V := W) (j := j)).symm.injective
  rw [Equiv.symm_apply_apply]
  change _ = unpack (relabel e (pack z))
  rw [unpack_natural, unpack_pack]

#print axioms frameEquiv_natural
end LinearFrames
