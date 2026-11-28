import Lib.LocalGL.Green.HallAlgebra

/-! Evaluate the stable-subspace sum of Hall.mul_simClassOf at the identity.
All signs and Gaussian normalizations occur after this reindexing. -/
namespace GreenIdentityPort

open Module New

variable {k V R : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
  [CommSemiring R]

/-- Every subspace is stable under the identity endomorphism. -/
def stableOneEquiv : StableSubspace (1 : End k V) ≃ Submodule k V where
  toFun W := W.val
  invFun U := ⟨U, fun _ hx => hx⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Module.Finite k V] in
lemma restrict_one (W : StableSubspace (1 : End k V)) :
    W.endOnSub = (1 : End k W) := by
  ext x
  rfl

omit [Module.Finite k V] in
lemma quotient_one (W : StableSubspace (1 : End k V)) :
    W.endOnQuot = (1 : End k (V ⧸ W.val)) := by
  apply Submodule.linearMap_qext
  ext x
  rfl

/-- This is the right side of Hall.mul_simClassOf for g=1 after passing
from finsum to the finite sum. It works for class functions valued in
any commutative semiring. -/
theorem sum_at_identity [Fintype (StableSubspace (1 : End k V))] [Fintype (Submodule k V)]
    (f h : SimClass k → R) :
    (∑ W : StableSubspace (1 : End k V), f (simClassOf W.endOnSub) *
      h (simClassOf W.endOnQuot)) =
    ∑ U : Submodule k V, f (simClassOf (1 : End k U)) *
      h (simClassOf (1 : End k (V ⧸ U))) := by
  apply Fintype.sum_equiv stableOneEquiv
  intro W
  rw [restrict_one, quotient_one]
  rfl

/-- At rank n an identity class can be represented on kⁿ. -/
def idValue (k : Type*) [Field k] (f : SimClass k → R) (n : ℕ) : R :=
  f (simClassOf (1 : End k (Fin n → k)))

omit [CommSemiring R] in
theorem idValue_finrank (f : SimClass k → R) :
    f (simClassOf (1 : End k V)) = idValue k f (finrank k V) := by
  apply congrArg f
  apply Quot.sound
  refine ⟨(LinearEquiv.funCongrLeft k k (finCongr (Module.finrank_fin_fun (R := k)))), ?_⟩
  apply LinearMap.ext
  intro v
  simp only [LinearEquiv.conj_apply_apply, Module.End.one_apply, LinearEquiv.apply_symm_apply]

/-- If f is concentrated in rank a and the ambient space has rank a+b,
the contribution is one common value for each a-dimensional subspace.
The second class function h need not be homogeneous. -/
theorem homogeneous_identity_sum [Fintype (StableSubspace (1 : End k V))]
    [Fintype (Submodule k V)] (f h : SimClass k → R) (a b : ℕ)
    (dimV : finrank k V = a+b)
    (support : ∀ j, j ≠ a → idValue k f j = 0) :
    (∑ W : StableSubspace (1 : End k V), f (simClassOf W.endOnSub) *
      h (simClassOf W.endOnQuot)) =
      (Finset.univ.filter (fun U : Submodule k V => finrank k U = a)).card •
        (idValue k f a * idValue k h b) := by
  classical
  rw [sum_at_identity, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [idValue_finrank f, idValue_finrank h]
  by_cases eqdim : finrank k U = a
  · have dimQ := U.finrank_quotient_add_finrank
    simp [eqdim, show finrank k (V ⧸ U) = b by omega]
  · simp [eqdim, support _ eqdim]

#print axioms sum_at_identity
#print axioms homogeneous_identity_sum
end GreenIdentityPort
