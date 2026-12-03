import New.UpperBound.Divisibility.EdgeRawResidueWords
import New.UpperBound.Divisibility.EdgeColengthNestedSum

/-!
# The native edge contraction on integral representatives

The raw source entries determine the edge sum in any commutative
coefficient ring. Map that sum using the same local inclusion or
residue quotient as all the individual raw entries.
-/

noncomputable section

namespace New

open Matrix
open scoped BigOperators

set_option autoImplicit false

variable {X B H : Type} {N k n : ℕ} [NeZero N] [Fintype B]
  [DecidableEq X] {R S : Type} [CommRing R] [CommRing S]

private def rawLetterRep (n : ℕ) (A : ZMod N → Matrix (Fin k) (Fin k) R) :
    Matrix (Exponents N k n) (Exponents N k n) R :=
  kroneckerPi fun s ↦ symPowMatrix n (A s)

private theorem rawLetterRep_map (f : R →+* S) (n : ℕ) (A : ZMod N → Matrix (Fin k) (Fin k) R)
    (i j : Exponents N k n) :
    f (rawLetterRep n A i j) = rawLetterRep n (fun s ↦ (A s).map f) i j := by
  change ((rawLetterRep n A).map f) i j = _
  rw [rawLetterRep, rawLetterRep]
  simp only [symPowMatrix_map, kroneckerPi_map]

/-- The original edge sum expressed using its unpowered letter
entries and its actual transition entries. -/
def rawEdgeContraction (A : RawEdgeInput X B H N k → R)
    (origin : X × B → X) (p : ℕ) (depth : Exponents N k n → ℕ)
    (x y : X) (α β : Exponents N k n) (i j : H) : R :=
  ∑ b : B, if origin (x,b) = y then
    A (.inr (.inr ((x,b),i,j))) *
      ∑ t : Exponents N k n, (p : R)^depth t *
        (rawLetterRep n (fun s u v ↦ A (.inl (((x,b),s),u,v))) β t *
          rawLetterRep n (fun s u v ↦ A (.inr (.inl ((b,s),u,v)))) t α)
    else 0

/-- Both the local embedding and the local quotient can be applied
before evaluating the original raw edge contraction. -/
theorem rawEdgeContraction_map (f : R →+* S) (A : RawEdgeInput X B H N k → R)
    (origin : X × B → X) (p : ℕ) (depth : Exponents N k n → ℕ)
    (x y : X) (α β : Exponents N k n) (i j : H) :
    f (rawEdgeContraction A origin p depth x y α β i j) =
      rawEdgeContraction (f ∘ A) origin p depth x y α β i j := by
  unfold rawEdgeContraction
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases h : origin (x,b) = y
  · simp only [ite_eq_left h, map_mul, map_sum, map_pow, map_natCast, Function.comp_apply]
    apply congrArg (f (A (.inr (.inr ((x,b),i,j)))) * ·)
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    exact congrArg ((p : S)^depth t * ·) (congrArg₂ (· * ·)
      (rawLetterRep_map f n (fun s u v ↦ A (.inl (((x,b),s),u,v))) β t)
      (rawLetterRep_map f n (fun s u v ↦ A (.inr (.inl ((b,s),u,v)))) t α))
  · simp only [ite_eq_right h, map_zero]

namespace FrobeniusCycle

variable {W : Type} [CommRing W] [IsLocalRing W] {r : ℕ}
  {I : Type} [Fintype X] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
  [Fintype (ParahoricCosets W k r)]

/-- The raw contraction has the exact order of the original matrix:
the origin letter uses the column exponent and the terminus letter
uses the row exponent. -/
theorem edgeHeckeMatrix_apply_eq_raw_contraction (T : FrobeniusCycle N W R)
    (J : I ≃ Exponents N k n × H) (𝓔 : EdgeCoordinates W R k r X H) (x y : X) (i j : I) :
    T.edgeHeckeMatrix n J 𝓔 (x,i) (y,j) =
      rawEdgeContraction (T.edgeRawInput 𝓔) 𝓔.origin T.p (T.depth k n r)
        x y (J i).1 (J j).1 (J i).2 (J j).2 := by
  rw [T.edgeHeckeMatrix_apply_depth_sum n J 𝓔 x y i j]
  rfl

/-- A raw word represented in a source coefficient ring evaluates an
actual original edge entry after the common source map. -/
theorem rawEdgeContraction_lift (T : FrobeniusCycle N W R)
    (J : I ≃ Exponents N k n × H) (𝓔 : EdgeCoordinates W R k r X H)
    (f : R →+* S) {A : Type} [CommRing A] (g : A →+* S)
    (a : RawEdgeInput X (ParahoricCosets W k r) H N k → A)
    (hRaw : ∀ u, g (a u) = f (T.edgeRawInput 𝓔 u)) (x y : X) (i j : I) :
    g (rawEdgeContraction a 𝓔.origin T.p (T.depth k n r) x y (J i).1 (J j).1 (J i).2 (J j).2) =
      f (T.edgeHeckeMatrix n J 𝓔 (x,i) (y,j)) := by
  rw [rawEdgeContraction_map, T.edgeHeckeMatrix_apply_eq_raw_contraction, rawEdgeContraction_map]
  congr 1
  funext u
  exact hRaw u

end FrobeniusCycle

end New

end
