import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.Polynomial.Content

/-! Recover a monic reduced denominator from a cross-multiplied identity.
The no-common-root adapter requires only that the denominator split. -/
namespace SphericalChain
open Polynomial
variable {F : Type*} [Field F] [DecidableEq F]
variable {P Q U V : F[X]}

theorem reducedRatio (hP : P.Monic) (hU : U.Monic)
    (ratio : P * V = Q * U) (coprime : IsCoprime U V) :
    P / GCDMonoid.gcd P Q = U := by
  obtain ⟨G, hG⟩ := coprime.dvd_of_dvd_mul_right (ratio ▸ dvd_mul_left U Q)
  have monicG : G.Monic := hU.of_mul_monic_left (hG ▸ hP)
  have hQ : Q = G * V := by
    apply mul_left_cancel₀ hU.ne_zero
    calc U * Q = P * V := (mul_comm _ _).trans ratio.symm
         _ = U * (G * V) := by rw [hG, mul_assoc]
  have gcdOne : GCDMonoid.gcd U V = 1 := by
    rw [← NormalizedGCDMonoid.normalize_gcd, normalize_eq_one]
    exact coprime.isUnit_of_dvd' (gcd_dvd_left _ _) (gcd_dvd_right _ _)
  rw [hG, mul_comm U G, hQ, gcd_mul_left, gcdOne, mul_one, monicG.normalize_eq_self]
  simp [monicG.ne_zero]

theorem reducedRatioOfDisjointRoots (hP : P.Monic) (hU : U.Monic)
    (hs : U.Splits) (ratio : P * V = Q * U)
    (disjoint : ∀ c, U.IsRoot c → ¬ V.IsRoot c) :
    P / GCDMonoid.gcd P Q = U := by
  apply reducedRatio hP hU ratio
  apply (gcd_isUnit_iff U V).1
  apply isUnit_iff_degree_eq_zero.2
  by_contra hn
  obtain ⟨a, ha⟩ := (hs.of_dvd hU.ne_zero (gcd_dvd_left U V)).exists_eval_eq_zero hn
  have root : (GCDMonoid.gcd U V).IsRoot a := ha
  exact disjoint a (root.dvd (gcd_dvd_left U V)) (root.dvd (gcd_dvd_right U V))

end SphericalChain
#print axioms SphericalChain.reducedRatioOfDisjointRoots
