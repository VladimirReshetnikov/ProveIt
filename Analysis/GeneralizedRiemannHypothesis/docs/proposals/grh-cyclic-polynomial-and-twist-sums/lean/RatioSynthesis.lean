import ResolventDet
import CyclicNumerator
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Roots

/-! The cross-multiplied determinant identity for the truncated spherical vectors.
The field may have any characteristic. zI-U must be invertible at the chosen
evaluation point. The Hecke polynomial value itself is allowed to vanish. -/
namespace SphericalDefect

open Matrix Module

variable {F n : Type*} [Field F] [Fintype n] [DecidableEq n]

/-- Pointwise determinant identity from a cofactor solution and its scalar mean. -/
theorem cofactorDetRatio (U : Matrix n n F) (x v : Matrix n Unit F)
    (L : Matrix Unit n F) (Q z p pq : F) (hQ : Q ≠ 0)
    (normalize : L*x = 1) (invert : IsUnit ((z • (1 : Matrix n n F)-U).det))
    (cofactor : (z • (1 : Matrix n n F)-U)*v = p • x)
    (mean : (Q-1)*z*(L*v) () () = pq-p) :
    let C := U - (1-Q⁻¹) • (x*L*U)
    Q*p*(z • (1 : Matrix n n F)-C).det = pq*(z • (1 : Matrix n n F)-U).det := by
  let A := z • (1 : Matrix n n F) - U
  have hA : IsUnit A.det := invert
  have hv : v = p • (A⁻¹*x) := by
    have h := congrArg (fun M => A⁻¹ * M) cofactor
    simpa only [← show A = z • (1 : Matrix n n F)-U from rfl,
      ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA, Matrix.one_mul,
      Matrix.mul_smul] using h
  have hmean : (Q-1)*z*(p*(L*A⁻¹*x) () ()) = pq-p := by
    simpa only [hv, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.smul_apply, smul_eq_mul] using mean
  dsimp only
  rw [determinantRatio U x L z (1-Q⁻¹) normalize invert]
  change Q*p*(A.det*(1-(1-Q⁻¹)+(1-Q⁻¹)*z*(L*A⁻¹*x) () ())) = pq*A.det
  have hpq : pq = (Q-1)*z*(p*(L*A⁻¹*x) () ()) + p := by linear_combination -hmean
  rw [hpq]
  field_simp [hQ]
  ring

/-- Matrix left multiplication, with a single column. -/
def onCols (U : Matrix n n F) : Matrix n Unit F →ₗ[F] Matrix n Unit F where
  toFun v := U*v
  map_add' u v := Matrix.mul_add U u v
  map_smul' a v := Matrix.mul_smul U a v

/-- Evaluation of a column at a fixed row. -/
def rowValue (L : Matrix Unit n F) : Matrix n Unit F →ₗ[F] F where
  toFun v := (L*v) () ()
  map_add' u v := by simp [Matrix.mul_add]
  map_smul' a v := by simp [Matrix.mul_smul]

/-- Given the source-facing forward recurrence, terminal vector, and normalized
spherical averages, the two determinants have the ratio P(qz)/(q^N P(z)). -/
theorem hornerDetRatio
    (U : Matrix n n F) (x : Matrix n Unit F) (L : Matrix Unit n F)
    (a : ℕ → F) (b : ℕ → Matrix n Unit F) (q z : F) (N : ℕ)
    (hq : q ≠ 0) (normalize : L*x = 1) (first : b 0 = x) (last : b N = 0)
    (step : ∀ j, U*b j = b (j+1) - a (j+1) • x)
    (mean : ∀ i, i ≤ N → (q^N-1)*(L*b i) () () = (q^(N-i)-1)*a i)
    (invert : IsUnit ((z • (1 : Matrix n n F)-U).det)) :
    let C := U - (1-(q^N)⁻¹) • (x*L*U)
    q^N * prefixValue a z N * (z • (1 : Matrix n n F)-C).det =
      prefixValue a (q*z) N * (z • (1 : Matrix n n F)-U).det := by
  apply cofactorDetRatio U x (numerator b z N) L _ _ _ _ (pow_ne_zero N hq) normalize invert
  · have h := telescope (onCols U) a b x first step z N
    simpa only [last, sub_zero, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.one_mul, onCols, LinearMap.coe_mk, AddHom.coe_mk] using h
  · have h0 : rowValue L (b 0) = 1 := by simp [rowValue, first, normalize]
    have h := averagedNumerator a b (rowValue L) q z N h0 mean N le_rfl
    simpa [rowValue, last, mul_assoc] using h

open Polynomial

/-- Monic Hecke coefficient list in descending order, in the same normalization
as the source-facing forward recurrence. -/
noncomputable def prefixPolynomial (a : ℕ → F) : ℕ → F[X]
  | 0 => 1
  | j+1 => X * prefixPolynomial a j + Polynomial.C (a (j+1))

theorem eval_prefixPolynomial (a : ℕ → F) (z : F) (N : ℕ) :
    (prefixPolynomial a N).eval z = prefixValue a z N := by
  induction N with
  | zero => simp [prefixPolynomial, prefixValue]
  | succ n ih => simp [prefixPolynomial, prefixValue, ih]

/-- The pointwise determinant theorem implies a polynomial identity on an
infinite field, including all singular evaluation points. -/
theorem hornerCharpolyRatio [Infinite F]
    (U : Matrix n n F) (x : Matrix n Unit F) (L : Matrix Unit n F)
    (a : ℕ → F) (b : ℕ → Matrix n Unit F) (q : F) (N : ℕ)
    (hq : q ≠ 0) (normalize : L*x = 1) (first : b 0 = x) (last : b N = 0)
    (step : ∀ j, U*b j = b (j+1) - a (j+1) • x)
    (mean : ∀ i, i ≤ N → (q^N-1)*(L*b i) () () = (q^(N-i)-1)*a i) :
    let P := prefixPolynomial a N
    let V := U - (1-(q^N)⁻¹) • (x*L*U)
    Polynomial.C (q^N) * P * V.charpoly = P.comp (Polynomial.C q * X) * U.charpoly := by
  dsimp only
  apply Polynomial.eq_of_infinite_eval_eq
  have inf := (Polynomial.finite_setOfPred_isRoot U.charpoly_monic.ne_zero).infinite_compl
  apply inf.mono
  intro z hz
  have scalar (t : F) : Matrix.scalar n t = t • (1 : Matrix n n F) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar, Matrix.diagonal, hij]
  have hunit : IsUnit ((z • (1 : Matrix n n F) - U).det) := by
    apply isUnit_iff_ne_zero.mpr
    change ¬ U.charpoly.eval z = 0 at hz
    simpa [Matrix.eval_charpoly, scalar] using hz
  have ratio := hornerDetRatio U x L a b q z N hq normalize first last step mean hunit
  change Polynomial.eval z _ = Polynomial.eval z _
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X,
    eval_prefixPolynomial, Matrix.eval_charpoly, scalar] using ratio

end SphericalDefect

#print axioms SphericalDefect.cofactorDetRatio
#print axioms SphericalDefect.hornerDetRatio

#print axioms SphericalDefect.hornerCharpolyRatio
