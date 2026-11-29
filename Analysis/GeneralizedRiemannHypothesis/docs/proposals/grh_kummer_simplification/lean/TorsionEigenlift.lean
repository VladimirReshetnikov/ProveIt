import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic.Module

/-!
# Removing a scalar-action defect before Kummer descent

Let `K` be the submodule containing torsion defects.  An endomorphism `T`
acts on `K` as the scalar `a`.  If a vector is a `lambda`-eigenvector modulo
`K`, and `lambda - a` is the unit `u`, then `(T - a) / u` gives its unique
actual eigenvector lift.  Commuting operators preserve all other prescribed
eigenrelations modulo `K`.

This is an abstract component only.  It does not construct the Jacobi-family,
Kummer, or local reciprocity adapters in the ProveIt development.
-/

namespace TorsionEigenlift

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The divided scalar difference. -/
def project (T : V →ₗ[R] V) (a : R) (u : Rˣ) : V →ₗ[R] V :=
  (↑u⁻¹ : R) • (T - a • LinearMap.id)

theorem project_apply (T : V →ₗ[R] V) (a : R) (u : Rˣ) (z : V) :
    project T a u z = (↑u⁻¹ : R) • (T z - a • z) := by
  rfl

/-- Every scalar-action defect is killed.  No injectivity or flatness is used. -/
theorem project_eq_zero_of_mem (K : Submodule R V) (T : V →ₗ[R] V)
    (a : R) (u : Rˣ) (hK : ∀ x ∈ K, T x = a • x) {x : V} (hx : x ∈ K) :
    project T a u x = 0 := by
  simp [project_apply, hK x hx]

/-- The answer is independent of a representative modulo the defect module. -/
theorem project_eq_of_sub_mem (K : Submodule R V) (T : V →ₗ[R] V)
    (a : R) (u : Rˣ) (hK : ∀ x ∈ K, T x = a • x)
    {z w : V} (hzw : z - w ∈ K) :
    project T a u z = project T a u w := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact project_eq_zero_of_mem K T a u hK hzw

/-- If `u = lambda - a`, projection changes an approximate eigenvector only
by a scalar multiple of its existing defect. -/
theorem project_sub (T : V →ₗ[R] V) (a lam : R) (u : Rˣ)
    (hu : (u : R) = lam - a) (z : V) :
    project T a u z - z = (↑u⁻¹ : R) • (T z - lam • z) := by
  calc
    project T a u z - z =
        (↑u⁻¹ : R) • (T z - a • z) -
          ((↑u⁻¹ : R) * (u : R)) • z := by simp [project_apply]
    _ = (↑u⁻¹ : R) • (T z - lam • z) := by rw [hu]; module

theorem project_sub_mem (K : Submodule R V) (T : V →ₗ[R] V)
    (a lam : R) (u : Rˣ) (hu : (u : R) = lam - a)
    {z : V} (hz : T z - lam • z ∈ K) :
    project T a u z - z ∈ K := by
  rw [project_sub T a lam u hu]
  exact K.smul_mem _ hz

/-- Every commuting eigenrelation modulo `K` becomes exact after projection. -/
theorem commuting_eigen (K : Submodule R V) (T S : V →ₗ[R] V)
    (a b : R) (u : Rˣ) (hK : ∀ x ∈ K, T x = a • x)
    (hcomm : ∀ x, S (T x) = T (S x))
    {z : V} (hz : S z - b • z ∈ K) :
    S (project T a u z) = b • project T a u z := by
  have hproj : S (project T a u z) - b • project T a u z =
      project T a u (S z - b • z) := by
    simp only [project_apply, map_smul, map_sub, hcomm]
  apply sub_eq_zero.mp
  rw [hproj]
  exact project_eq_zero_of_mem K T a u hK hz

theorem eigen (K : Submodule R V) (T : V →ₗ[R] V)
    (a lam : R) (u : Rˣ) (hK : ∀ x ∈ K, T x = a • x)
    {z : V} (hz : T z - lam • z ∈ K) :
    T (project T a u z) = lam • project T a u z :=
  commuting_eigen K T T a lam u hK (fun _ => rfl) hz

/-- On an exact eigenvector the divided difference is the identity. -/
theorem project_eq_self (T : V →ₗ[R] V) (a lam : R) (u : Rˣ)
    (hu : (u : R) = lam - a) {z : V} (hz : T z = lam • z) :
    project T a u z = z := by
  apply sub_eq_zero.mp
  rw [project_sub T a lam u hu, hz, sub_self, smul_zero]

/-- The projected vector is the unique exact eigenvector in its prescribed
coset modulo `K`. -/
theorem unique_lift (K : Submodule R V) (T : V →ₗ[R] V)
    (a lam : R) (u : Rˣ) (hu : (u : R) = lam - a)
    (hK : ∀ x ∈ K, T x = a • x) {z y : V}
    (hy : y - z ∈ K) (hy_eigen : T y = lam • y) :
    y = project T a u z := by
  rw [← project_eq_self T a lam u hu hy_eigen]
  exact project_eq_of_sub_mem K T a u hK hy

end TorsionEigenlift

#print axioms TorsionEigenlift.commuting_eigen
#print axioms TorsionEigenlift.unique_lift
