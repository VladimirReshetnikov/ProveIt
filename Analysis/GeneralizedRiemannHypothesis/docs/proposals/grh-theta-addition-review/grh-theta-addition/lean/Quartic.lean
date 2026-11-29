import Mathlib.RingTheory.Ideal.Prime
import Mathlib.Tactic.Ring

/-! Integral certificates for the quartics of the CM Kummer coordinate.
The input k is the square of the repository parameter c. -/
namespace Quartic
variable {R : Type*} [CommRing R]

def F (x y : R) : R := (x^2 - y^2)^2
def G (k x y : R) : R := x*y*(4*x^2 + k*x*y + 4*y^2)
def disc (k : R) : R := k^2 - 64

theorem discriminant_identity (k x y : R) :
    disc k * (x*y)^3 =
      (k*(x*y) - 4*(x^2 + y^2)) * G k x y + 16*(x*y)*F x y := by
  unfold disc G F
  ring

/-- A homogeneous Bezout identity with coefficients in Z[k], before any localization. -/
theorem bezout (k x y : R) :
    disc k*x^7 =
      (x*(disc k*x^2 - 8*k*x*y - 48*y^2))*F x y +
      (k*x*(2*x^2-y^2) + 4*y*(3*y^2-5*x^2))*G k x y := by
  unfold disc F G
  ring

theorem common_zero_mod_prime {I : Ideal R} (hI : I.IsPrime) {k x y : R}
    (hk : disc k ∉ I) (hf : F x y ∈ I) (hg : G k x y ∈ I) : x ∈ I ∧ y ∈ I := by
  have first {a b : R} (h₁ : F a b ∈ I) (h₂ : G k a b ∈ I) : a ∈ I := by
    have h : disc k * a^7 ∈ I := by
      rw [bezout]
      exact I.add_mem (I.mul_mem_left _ h₁) (I.mul_mem_left _ h₂)
    exact hI.mem_of_pow_mem 7 ((hI.mem_or_mem h).resolve_left hk)
  have swap₁ : F y x = F x y := by unfold F; ring
  have swap₂ : G k y x = G k x y := by unfold G; ring
  exact ⟨first hf hg, first (swap₁ ▸ hf) (swap₂ ▸ hg)⟩

#print axioms discriminant_identity
#print axioms bezout
#print axioms common_zero_mod_prime
end Quartic
