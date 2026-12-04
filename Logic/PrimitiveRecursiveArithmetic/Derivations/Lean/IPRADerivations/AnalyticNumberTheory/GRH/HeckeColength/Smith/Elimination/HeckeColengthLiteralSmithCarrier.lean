import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthNumericSmithCarrier
import IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Smith.Elimination.HeckeColengthSmithRootReading

/-! Read the actual numerical Smith carrier in the native finite quotient coordinates. -/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthLiteralSmithCarrier

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue)
open StandardGaussianFiniteFolds (eval_numeral)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthIrreducibleSearch (firstMonicIrreducibleWord)
open HeckeColengthMonicTensor (monicProductWord)
open HeckeColengthMonicTensorReading (residueMonicPolynomial)
open HeckeColengthMonicWordLift (prescribedMonicWord)
open HeckeColengthNumericSmithCarrier (packedSmithExponents read_numeric_packed_smith_carrier)
open HeckeColengthPackedMinor (modulus width)
open HeckeColengthPackedSmithInput (packedSmithInput)
open HeckeColengthRawWordEdge (readRawRow)
open HeckeColengthRectangularPrefix (rectangularCoefficientPrefix)
open HeckeColengthRectangularQuotientReading (readRectangularResidueMatrix)
open HeckeColengthResidueAlgebra (readResidueVector)
open HeckeColengthResidueUnitDeterminant (rawPacketFromTensor)
open HeckeColengthSmithRootReading (read_generated_smith_root_polynomial)
open Matrix Polynomial
open scoped BigOperators Polynomial

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {R : Type*} [CommRing R]

private def numeral (j : ℕ) : PTm 0 := num j

/-- The word selected by the actual finite prime-field search. -/
def smithPrimeMonicWord (p d : ℕ) : ℕ :=
  termValue (firstMonicIrreducibleWord (numeral p) (numeral d)) Fin.elim0

private def carrierTable (p d S W X m H : ℕ) : PTm 0 :=
  let q := pw (numeral p) (succ (numeral H))
  let C := monicProductWord q (numeral d) (prescribedMonicWord (numeral p) (succ (numeral H)) (numeral d))
  let P := rawPacketFromTensor q (numeral d) C (numeral S)
  let A := packedSmithInput P (numeral W) (numeral m) (numeral m)
  let E := packedSmithExponents (numeral H) (numeral X) (numeral m)
  rectangularCoefficientPrefix P C A (numeral p) E (numeral m) (numeral m) (numeral m)

/-- The actual carrier as a matrix over the given quotient,
indexed by the original coordinate basis `Fin m`. -/
def literalSmithCarrier (p d S W X m H : ℕ) (φ : ZMod (p^(H+1)) →+* R) (z : R) :
    Matrix (Fin m) (Fin m) R :=
  fun i j => ∑ l : Fin d, φ (termValue (entry (cell (carrierTable p d S W X m H)
    (numeral i.val) (numeral j.val)) (numeral l.val)) Fin.elim0) * z^l.val

private def castZMod {a b : ℕ} (h : a = b) : ZMod a →+* ZMod b :=
  h ▸ RingHom.id (ZMod a)

/-- The transport to the original quotient changes neither the
natural scalar digits nor the order of the coordinate basis. -/
theorem literal_smith_carrier_certificate (p d S W X m H : ℕ)
    (hp : p.Prime) (hd : 0 < d) (hm : 0 < m)
    (budget : (∑ j : Fin m, (X / (H+2)^j.val) % (H+2)) ≤ H)
    (φ : ZMod (p^(H+1)) →+* R) (z : R)
    (root : (Polynomial.X^d + ∑ i ∈ Finset.range d,
      monomial i (((smithPrimeMonicWord p d / p^i) % p : ℕ) : ZMod (p^(H+1)))).eval₂ φ z = 0) :
    let U := literalSmithCarrier p d S W X m H φ z
    let Y : Matrix (Fin m) (Fin m) R := fun i j =>
      ∑ l : Fin d, φ (((W / (p^(H+1))^(l.val+d*(j.val+m*i.val))) % p^(H+1) : ℕ) : ZMod (p^(H+1))) * z^l.val
    U.det ∣ (p : R)^H ∧
      ∀ i j, (p : R)^((X / (H+2)^j.val) % (H+2)) ∣ (U * Y) i j := by
  intro U Y
  classical
  let v : Fin 0 → ℕ := Fin.elim0
  let p' := numeral p
  let D := numeral d
  let h := numeral H
  let n := numeral m
  let W' := numeral W
  let S' := numeral S
  let X' := numeral X
  let q := pw p' (succ h)
  let F := prescribedMonicWord p' (succ h) D
  let C := monicProductWord q D F
  let P := rawPacketFromTensor q D C S'
  let B := carrierTable p d S W X m H
  let b := width P
  let Q := termValue (modulus P) v
  have numRead (a : ℕ) : termValue (numeral a) v = a := eval_numeral a v
  have prime' : (termValue p' v).Prime := by simpa only [p', numRead] using hp
  have degree' : 0 < termValue D v := by simpa only [D, numRead] using hd
  have length' : 0 < termValue n v := by simpa only [n, numRead] using hm
  have poly := read_generated_smith_root_polynomial (e := v) p' D S' h
    (by simpa only [p', numRead] using hp.one_lt)
  have modEq : Q = p^(H+1) := by simpa only [Q, P, C, F, q, p', h, numRead] using poly.1
  have widthEq : termValue b v = d := by simpa only [b, P, C, F, q, D, numRead] using poly.2.1
  have lengthEq : termValue n v = m := numRead m
  let row : Fin m ≃ Fin (termValue n v) := finCongr lengthEq.symm
  let coord : Fin d ≃ Fin (termValue b v) := finCongr widthEq.symm
  let φ' := φ.comp (castZMod modEq)
  let basis := fun l : Fin (termValue b v) => z^l.val
  have root' : Polynomial.eval₂ φ' z
      (residueMonicPolynomial Q (termValue b v) (termValue F v)) = 0 := by
    rw [show residueMonicPolynomial Q (termValue b v) (termValue F v) = Polynomial.X^d +
      ∑ i ∈ Finset.range d, monomial i (((smithPrimeMonicWord p d / p^i) % p : ℕ) : ZMod Q) by
        simpa only [Q, b, P, C, F, q, D, p', h, numRead, smithPrimeMonicWord, v] using poly.2.2]
    simpa only [eval₂_add, eval₂_pow, eval₂_X, eval₂_finsetSum, eval₂_monomial, map_natCast] using root
  have budget' : (∑ j : Fin (termValue n v), (termValue X' v / (termValue h v + 2)^j.val) %
      (termValue h v+2)) ≤ termValue h v := by
    rw [← row.sum_comp]
    simpa only [row, finCongr_apply, Fin.val_cast, X', h, numRead] using budget
  have cert := read_numeric_packed_smith_carrier (e := v) p' D S' W' X' n n h prime' degree' length'
    budget' φ' z root'
  let U' := readRectangularResidueMatrix φ' B n n b basis
  let Y' : Matrix (Fin (termValue n v)) (Fin (termValue n v)) R :=
    fun i j => readRawRow φ' W' (num j.val + n*num i.val) basis
  change U'.det ∣ (termValue p' v : R)^termValue h v ∧
    (∀ i j, (termValue p' v : R)^((termValue X' v / (termValue h v+2)^j.val) %
      (termValue h v+2)) ∣ (U' * Y') i j) at cert
  have agreeU : U'.submatrix row row = U := by
    ext i j
    change readResidueVector φ' (cell B (num (row i).val) (num (row j).val)) b basis = U i j
    unfold readResidueVector
    rw [← coord.sum_comp]
    simp only [U, literalSmithCarrier, B, row, coord, finCongr_apply, Fin.val_cast, basis, numeral, map_natCast, v]
  have agreeY : Y'.submatrix row row = Y := by
    ext i j
    change readRawRow φ' W' (num (row j).val + n*num (row i).val) basis = Y i j
    unfold readRawRow
    rw [← coord.sum_comp]
    simp only [Y, row, coord, finCongr_apply, Fin.val_cast, basis, W', n, numRead,
      eval_numeral, StandardArithmetic.eval_mul, StandardArithmetic.eval_add, map_natCast,
      show termValue (width P) v = d from widthEq, show termValue (modulus P) v = _ from modEq]
  refine ⟨?_, fun i j => ?_⟩
  · rw [← agreeU, det_submatrix_equiv_self]
    simpa only [p', h, numRead] using cert.1
  · have hmul := submatrix_mul_equiv U' Y' row row row
    rw [← agreeU, ← agreeY, hmul]
    change (p : R)^((X / (H+2)^j.val) % (H+2)) ∣ (U' * Y') (row i) (row j)
    simpa only [p', h, X', numRead, row, finCongr_apply, Fin.val_cast] using cert.2 (row i) (row j)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.HeckeColengthLiteralSmithCarrier
