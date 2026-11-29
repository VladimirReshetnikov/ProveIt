import RatioSynthesis
import ReducedRatio

/-! The spherical-polynomial formula from a Horner recurrence, normalized means,
and spectral disjointness. In the Hermitian application the strict radius bound
gives disjointness. The result concerns the matrix in a basis of the cyclic space. -/
namespace SphericalDefect

open Matrix Polynomial
variable {F n : Type*} [Field F] [DecidableEq F] [Fintype n] [DecidableEq n]

omit [DecidableEq F] in
theorem prefixPolynomial_monic (a : ℕ → F) (j : ℕ) : (prefixPolynomial a j).Monic := by
  induction j with
  | zero => simp [prefixPolynomial]
  | succ j ih =>
    apply (monic_X.mul ih).add_of_left
    have hne : (X : F[X]) * prefixPolynomial a j ≠ 0 := mul_ne_zero X_ne_zero ih.ne_zero
    refine degree_C_le.trans_lt ?_
    rw [degree_eq_natDegree hne, natDegree_X_mul ih.ne_zero]
    norm_cast
    exact Nat.succ_pos _

/-- The recurrence and its normalized spherical means determine the characteristic
polynomial of the visible operator after disjointness has been established.
This version works over any infinite field on which U's characteristic polynomial
splits. All gcds are the monic polynomial gcd. -/
theorem cyclicCharacteristicPolynomial [Infinite F]
    (U : Matrix n n F) (x : Matrix n Unit F) (L : Matrix Unit n F)
    (a : ℕ → F) (b : ℕ → Matrix n Unit F) (q : F) (N : ℕ)
    (hq : q ≠ 0) (normalize : L*x = 1) (first : b 0 = x) (last : b N = 0)
    (step : ∀ j, U*b j = b (j+1) - a (j+1) • x)
    (mean : ∀ i, i ≤ N → (q^N-1)*(L*b i) () () = (q^(N-i)-1)*a i)
    (split : U.charpoly.Splits)
    (disjoint : ∀ c, U.charpoly.IsRoot c →
      ¬ (U - (1-(q^N)⁻¹) • (x*L*U)).charpoly.IsRoot c) :
    let P := prefixPolynomial a N
    let Q := C ((q^N)⁻¹) * P.comp (C q * X)
    U.charpoly = P / GCDMonoid.gcd P Q := by
  dsimp only
  symm
  apply SphericalChain.reducedRatioOfDisjointRoots
    (prefixPolynomial_monic a N) U.charpoly_monic split _ disjoint
  have ratio := hornerCharpolyRatio U x L a b q N hq normalize first last step mean
  have left := congrArg (fun p : F[X] => C ((q^N)⁻¹)*p) ratio
  simpa only [← mul_assoc, ← C_mul, inv_mul_cancel₀ (pow_ne_zero N hq), map_one, one_mul] using left

end SphericalDefect
#print axioms SphericalDefect.cyclicCharacteristicPolynomial
