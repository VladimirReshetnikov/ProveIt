import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.NNRat.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Field.Rat

/-! A pointed extra entry is either fresh, repeated, or absent.
    The decomposition is natural under embeddings of the alphabet. -/
namespace PointedTuples

abbrev Tuples (S : Type*) (j : ℕ) := Fin j ↪ S
abbrev Split (S : Type*) (j : ℕ) :=
  Tuples S (j + 1) ⊕ (Fin (j + 1) × Tuples S j)

variable {S T : Type*} {j : ℕ}

/-- Recover the extra entry and the original tuple from the decomposition. -/
def unpack : Split S j → Option S × Tuples S j
  | .inl v => (some (v 0), (Equiv.embeddingFinSucc j S v).1)
  | .inr (k, v) => ((finSuccEquiv j k).map v, v)

private noncomputable def pack : Option S × Tuples S j → Split S j := by
  classical
  exact fun p => match p with
    | (none, v) => .inr (0, v)
    | (some a, v) =>
      if h : a ∈ Set.range v then .inr (h.choose.succ, v)
      else .inl ((Equiv.embeddingFinSucc j S).symm ⟨v, a, h⟩)

private theorem unpack_pack : Function.LeftInverse (@unpack S j) pack := by
  rintro ⟨a, v⟩
  cases a with
  | none => simp [pack, unpack]
  | some a =>
    by_cases h : a ∈ Set.range v
    · simp [pack, unpack, h, h.choose_spec]
    · simp [pack, unpack, h]

private theorem pack_unpack : Function.RightInverse (@unpack S j) pack := by
  intro z
  rcases z with v | ⟨k, v⟩
  · let z := Equiv.embeddingFinSucc j S v
    have hf : v 0 ∉ Set.range z.1 := z.2.2
    change pack (some (v 0), z.1) = Sum.inl v
    rw [pack, dite_eq_right hf]
    congr 1
    exact (Equiv.embeddingFinSucc j S).symm_apply_apply v
  · refine Fin.cases ?_ (fun i => ?_) k
    · simp [unpack, pack]
    · have h : v i ∈ Set.range v := ⟨i, rfl⟩
      simp [unpack, pack, h]

/-- Decomposes the product into the next tuple space and j+1 old tuple spaces. -/
noncomputable def pointedTupleEquiv :
    (Option S × Tuples S j) ≃ Split S j :=
  ⟨pack, unpack, unpack_pack, pack_unpack⟩

/-- Relabel the alphabet component of either summand. -/
def relabel (e : S ↪ T) : Split S j → Split T j :=
  Sum.map (fun v => v.trans e) (Prod.map id (fun v => v.trans e))

theorem unpack_natural (e : S ↪ T) (z : Split S j) :
    unpack (relabel e z) = Prod.map (Option.map e) (fun v => v.trans e) (unpack z) := by
  rcases z with v | ⟨k, v⟩
  · rfl
  · refine Fin.cases ?_ (fun i => ?_) k <;> simp [unpack, relabel]

/-- In particular the decomposition commutes with every group acting by permutations. -/
theorem pointedTupleEquiv_natural (e : S ↪ T) (z : Option S × Tuples S j) :
    pointedTupleEquiv (Prod.map (Option.map e) (fun v => v.trans e) z) =
      relabel e (pointedTupleEquiv z) := by
  apply (pointedTupleEquiv (S := T) (j := j)).symm.injective
  change unpack (pack _) = unpack (relabel e (pack z))
  rw [unpack_natural, unpack_pack, unpack_pack]

open scoped NNRat

/-- Multiplicativity on the two short exact sequences gives the same value
    whenever the kernel and quotient values are exchanged. This uses only
    commutativity, including when one factor vanishes. -/
theorem equal_of_exchanged_factors {M : Type*} [CommMonoid M] {a b u v : M}
    (ha : a = u * v) (hb : b = v * u) : a = b :=
  ha.trans ((mul_comm _ _).trans hb.symm)

/-- Descend from an empty tuple space through the scalar recurrence.
    Each exponent is positive, so no division by the value of a module occurs. -/
theorem descend_tuple_values (a : ℕ → ℚ≥0) (n : ℕ) (htop : a (n + 1) = 1)
    (hstep : ∀ j ≤ n, a (j + 1) * a j ^ (j + 1) = 1) : a 0 = 1 := by
  refine Nat.decreasingInduction (motive := fun j _ => a j = 1) ?_ htop (Nat.zero_le _)
  intro j hj ih
  have h := hstep j (Nat.lt_succ_iff.mp hj)
  rw [ih, one_mul] at h
  exact (pow_eq_one_iff_of_nonneg zero_le j.succ_ne_zero).mp h

#print axioms pointedTupleEquiv_natural
#print axioms equal_of_exchanged_factors
#print axioms descend_tuple_values

end PointedTuples
