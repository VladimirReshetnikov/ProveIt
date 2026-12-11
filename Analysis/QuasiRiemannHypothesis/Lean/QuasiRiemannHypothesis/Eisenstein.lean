import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Zify

/-!
# Eisenstein Integers `𝒪 = ℤ[ω]` and Elementary Ideal Arithmetic

This module establishes the foundational ring `𝒪 = ℤ[ω]` (`ω = exp(2πi/3)`) for the
formalization of *"The Quasi-Riemann Hypothesis"* (`paper2.tex`):

* `EisensteinInt`: elements `a + b ω` with `CommRing`, `IsDomain`, `EuclideanDomain`,
  `NormalizedGCDMonoid`, `UniqueFactorizationMonoid`, and `PrincipalIdealRing` instances.
* Complex embedding `EisensteinInt.toComplex`, norm `normZ` / `normNat`, conjugation `conj`,
  and the ramified prime `lam = 1 + 2 ω = i √3`.
* The six units `units6`, primary elements `IsPrimary` (`n ≡ 1 (mod 3)`), and unique primary
  associates `primaryGen` for elements coprime to `3`.
* Ideal arithmetic on primary elements: `primaryDivisors`, divisor count `tauDiv`, Möbius
  function `mu` with multiplicativity on coprime primaries.
* Lattice counting and reciprocal-norm bounds (`card_ballFinset_le`, `sum_inv_norm_le`,
  `summable_inv_norm_sq`).
* Additive characters `eBrief` (`exp(2πi(z + z̄))`) and `eAdd` (`exp(4πi Im(z)/√3)`),
  verifying `eAdd z = eBrief (z / λ)` and `𝒪`-periodicity.
-/

noncomputable section

open Complex Real Finset
open scoped Classical

namespace QuasiRiemannHypothesis

/-- An Eisenstein integer `a + b ω`, where `ω = exp(2πi/3)` satisfies `ω² + ω + 1 = 0`. -/
@[ext]
structure EisensteinInt where
  a : ℤ
  b : ℤ
  deriving DecidableEq, Repr

namespace EisensteinInt

instance : Zero EisensteinInt := ⟨⟨0, 0⟩⟩
instance : One EisensteinInt := ⟨⟨1, 0⟩⟩
instance : Add EisensteinInt := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg EisensteinInt := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub EisensteinInt := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Mul EisensteinInt :=
  ⟨fun x y => ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩⟩

@[simp] lemma zero_a : (0 : EisensteinInt).a = 0 := rfl
@[simp] lemma zero_b : (0 : EisensteinInt).b = 0 := rfl
@[simp] lemma one_a : (1 : EisensteinInt).a = 1 := rfl
@[simp] lemma one_b : (1 : EisensteinInt).b = 0 := rfl
@[simp] lemma add_a (x y : EisensteinInt) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : EisensteinInt) : (x + y).b = x.b + y.b := rfl
@[simp] lemma neg_a (x : EisensteinInt) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : EisensteinInt) : (-x).b = -x.b := rfl
@[simp] lemma sub_a (x y : EisensteinInt) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b (x y : EisensteinInt) : (x - y).b = x.b - y.b := rfl
@[simp] lemma mul_a (x y : EisensteinInt) : (x * y).a = x.a * y.a - x.b * y.b := rfl
@[simp] lemma mul_b (x y : EisensteinInt) :
    (x * y).b = x.a * y.b + x.b * y.a - x.b * y.b := rfl

instance : CommRing EisensteinInt where
  add_assoc x y z := by ext <;> simp <;> ring
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  add_comm x y := by ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by ext <;> simp
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_comm x y := by ext <;> simp <;> ring
  natCast n := ⟨n, 0⟩
  natCast_zero := rfl
  natCast_succ n := by ext <;> simp
  intCast n := ⟨n, 0⟩
  intCast_ofNat n := rfl
  intCast_negSucc n := by
    ext
    · change Int.negSucc n = -(↑(n + 1) : ℤ); omega
    · rfl

@[simp] lemma intCast_a (n : ℤ) : (n : EisensteinInt).a = n := rfl
@[simp] lemma intCast_b (n : ℤ) : (n : EisensteinInt).b = 0 := rfl
@[simp] lemma natCast_a (n : ℕ) : (n : EisensteinInt).a = n := rfl
@[simp] lemma natCast_b (n : ℕ) : (n : EisensteinInt).b = 0 := rfl
@[simp] lemma two_a : (2 : EisensteinInt).a = 2 := rfl
@[simp] lemma two_b : (2 : EisensteinInt).b = 0 := rfl
@[simp] lemma three_a : (3 : EisensteinInt).a = 3 := rfl
@[simp] lemma three_b : (3 : EisensteinInt).b = 0 := rfl

instance : Nontrivial EisensteinInt := ⟨⟨0, 1, by intro h; exact zero_ne_one (congrArg a h)⟩⟩

/-- The primitive cube root of unity `ω = exp(2πi/3)`. -/
def omega : EisensteinInt := ⟨0, 1⟩

/-- The ramified prime `λ = 1 + 2 ω = i √3`, satisfying `λ² = -3`. -/
def lam : EisensteinInt := ⟨1, 2⟩

@[simp] lemma omega_a : omega.a = 0 := rfl
@[simp] lemma omega_b : omega.b = 1 := rfl
@[simp] lemma lam_a : lam.a = 1 := rfl
@[simp] lemma lam_b : lam.b = 2 := rfl

lemma omega_sq : omega ^ 2 = -1 - omega := by
  ext <;> simp [sq, omega]

lemma omega_cube : omega ^ 3 = 1 := by
  ext <;> simp [pow_three, omega]

lemma lam_sq : lam ^ 2 = -3 := by
  ext <;> simp [sq, lam]

lemma mk_eq_add_mul_omega (x : EisensteinInt) :
    x = (x.a : EisensteinInt) + (x.b : EisensteinInt) * omega := by
  ext <;> simp [omega]

/-- Complex conjugation on `ℤ[ω]`: `conj(a + b ω) = (a - b) - b ω`. -/
def conj (x : EisensteinInt) : EisensteinInt := ⟨x.a - x.b, -x.b⟩

@[simp] lemma conj_a (x : EisensteinInt) : (conj x).a = x.a - x.b := rfl
@[simp] lemma conj_b (x : EisensteinInt) : (conj x).b = -x.b := rfl

@[simp] lemma conj_conj (x : EisensteinInt) : conj (conj x) = x := by
  ext <;> simp

@[simp] lemma conj_zero : conj 0 = 0 := by ext <;> simp
@[simp] lemma conj_one : conj 1 = 1 := by ext <;> simp
@[simp] lemma conj_add (x y : EisensteinInt) : conj (x + y) = conj x + conj y := by
  ext <;> simp <;> ring
@[simp] lemma conj_neg (x : EisensteinInt) : conj (-x) = -conj x := by
  ext
  · simp; ring
  · simp
@[simp] lemma conj_mul (x y : EisensteinInt) : conj (x * y) = conj x * conj y := by
  ext <;> simp <;> ring
@[simp] lemma conj_lam : conj lam = -lam := by
  ext <;> simp [lam]

/-- Integer norm `N(a + b ω) = a² - a b + b²`. -/
def normZ (x : EisensteinInt) : ℤ := x.a ^ 2 - x.a * x.b + x.b ^ 2

lemma normZ_nonneg (x : EisensteinInt) : 0 ≤ normZ x := by
  unfold normZ
  nlinarith [sq_nonneg (2 * x.a - x.b), sq_nonneg x.b]

lemma four_mul_normZ (x : EisensteinInt) :
    4 * normZ x = (2 * x.a - x.b) ^ 2 + 3 * x.b ^ 2 := by
  unfold normZ; ring

lemma four_mul_normZ' (x : EisensteinInt) :
    4 * normZ x = (2 * x.b - x.a) ^ 2 + 3 * x.a ^ 2 := by
  unfold normZ; ring

@[simp] lemma normZ_zero : normZ 0 = 0 := by simp [normZ]
@[simp] lemma normZ_one : normZ 1 = 1 := by simp [normZ]
@[simp] lemma normZ_omega : normZ omega = 1 := by simp [normZ, omega]
@[simp] lemma normZ_lam : normZ lam = 3 := by simp [normZ, lam]
@[simp] lemma normZ_neg (x : EisensteinInt) : normZ (-x) = normZ x := by simp [normZ]
@[simp] lemma normZ_conj (x : EisensteinInt) : normZ (conj x) = normZ x := by
  unfold normZ conj; dsimp; ring

lemma normZ_mul (x y : EisensteinInt) : normZ (x * y) = normZ x * normZ y := by
  unfold normZ; simp; ring

lemma mul_conj (x : EisensteinInt) : x * conj x = (normZ x : EisensteinInt) := by
  ext
  · change x.a * (x.a - x.b) - x.b * -x.b = x.a ^ 2 - x.a * x.b + x.b ^ 2; ring
  · change x.a * -x.b + x.b * (x.a - x.b) - x.b * -x.b = 0; ring

lemma normZ_eq_zero {x : EisensteinInt} : normZ x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h1 := four_mul_normZ x
    have h2 := four_mul_normZ' x
    have hb : x.b = 0 := by nlinarith [sq_nonneg (2 * x.a - x.b), sq_nonneg x.b]
    have ha : x.a = 0 := by nlinarith [sq_nonneg (2 * x.b - x.a), sq_nonneg x.a]
    ext <;> assumption
  · rintro rfl; simp

/-- Natural-number norm `N(x) ∈ ℕ`. -/
def normNat (x : EisensteinInt) : ℕ := (normZ x).toNat

@[simp] lemma normNat_coe_int (x : EisensteinInt) : (normNat x : ℤ) = normZ x :=
  Int.toNat_of_nonneg (normZ_nonneg x)

@[simp] lemma normNat_zero : normNat 0 = 0 := by simp [normNat]
@[simp] lemma normNat_one : normNat 1 = 1 := by simp [normNat]
@[simp] lemma normNat_omega : normNat omega = 1 := by simp [normNat]
@[simp] lemma normNat_lam : normNat lam = 3 := by simp [normNat]
@[simp] lemma normNat_neg (x : EisensteinInt) : normNat (-x) = normNat x := by simp [normNat]
@[simp] lemma normNat_conj (x : EisensteinInt) : normNat (conj x) = normNat x := by simp [normNat]

lemma normNat_mul (x y : EisensteinInt) : normNat (x * y) = normNat x * normNat y := by
  apply Int.ofNat.inj
  simp [normZ_mul]

lemma normNat_pow (x : EisensteinInt) (k : ℕ) : normNat (x ^ k) = normNat x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, normNat_mul, ih, pow_succ]

lemma normNat_eq_zero {x : EisensteinInt} : normNat x = 0 ↔ x = 0 := by
  rw [← Int.ofNat_inj, normNat_coe_int, Nat.cast_zero, normZ_eq_zero]

lemma normNat_pos {x : EisensteinInt} (hx : x ≠ 0) : 0 < normNat x :=
  Nat.pos_of_ne_zero (mt normNat_eq_zero.mp hx)

lemma normNat_intCast (n : ℤ) : normNat (n : EisensteinInt) = n.natAbs ^ 2 := by
  apply Int.ofNat.inj
  simp [normZ, sq_abs]

lemma normNat_natCast (n : ℕ) : normNat (n : EisensteinInt) = n ^ 2 := by
  apply Int.ofNat.inj
  simp [normZ]

instance : NoZeroDivisors EisensteinInt where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    have h : normNat x * normNat y = 0 := by rw [← normNat_mul, hxy, normNat_zero]
    rcases Nat.mul_eq_zero.mp h with hx | hy
    · exact Or.inl (normNat_eq_zero.mp hx)
    · exact Or.inr (normNat_eq_zero.mp hy)

instance : IsDomain EisensteinInt := NoZeroDivisors.to_isDomain _

/-! ### Complex embedding -/

/-- The primitive cube root of unity `ω = -1/2 + i √3/2 ∈ ℂ`. -/
def omegaC : ℂ := ((-1 / 2 : ℝ) : ℂ) + Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ)

lemma omegaC_re : omegaC.re = -1 / 2 := by
  simp [omegaC]

lemma omegaC_im : omegaC.im = Real.sqrt 3 / 2 := by
  simp [omegaC]

lemma omegaC_sq : omegaC ^ 2 = -1 - omegaC := by
  apply Complex.ext
  · simp [sq, omegaC_re, omegaC_im]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp [sq, omegaC_re, omegaC_im]
    ring

/-- The canonical ring embedding `ℤ[ω] →+* ℂ`. -/
def toComplex : EisensteinInt →+* ℂ where
  toFun x := (x.a : ℂ) + (x.b : ℂ) * omegaC
  map_one' := by simp
  map_mul' x y := by
    simp only [mul_a, mul_b, Int.cast_sub, Int.cast_add, Int.cast_mul]
    have hsq := omegaC_sq
    linear_combination -(x.b : ℂ) * (y.b : ℂ) * hsq
  map_zero' := by simp
  map_add' x y := by simp only [add_a, add_b, Int.cast_add]; ring

@[simp] lemma toComplex_omega : toComplex omega = omegaC := by simp [toComplex, omega]

lemma toComplex_re (x : EisensteinInt) : (toComplex x).re = (x.a : ℝ) - (x.b : ℝ) / 2 := by
  simp [toComplex, omegaC_re, omegaC_im]; ring

lemma toComplex_im (x : EisensteinInt) : (toComplex x).im = (x.b : ℝ) * Real.sqrt 3 / 2 := by
  simp [toComplex, omegaC_re, omegaC_im]; ring

lemma toComplex_lam : toComplex lam = Complex.I * (Real.sqrt 3 : ℂ) := by
  apply Complex.ext
  · simp [toComplex_re, lam]
  · simp [toComplex_im, lam]

lemma toComplex_conj (x : EisensteinInt) : toComplex (conj x) = starRingEnd ℂ (toComplex x) := by
  apply Complex.ext
  · simp [toComplex_re, conj]; ring
  · simp [toComplex_im, conj]; ring

lemma normSq_toComplex (x : EisensteinInt) : Complex.normSq (toComplex x) = (normNat x : ℝ) := by
  have h1 : Complex.normSq (toComplex x) = (toComplex x).re ^ 2 + (toComplex x).im ^ 2 := by
    simp [Complex.normSq_apply, sq]
  rw [h1, toComplex_re, toComplex_im]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcast : (normNat x : ℝ) = (normZ x : ℝ) := by
    rw [← Int.cast_natCast, normNat_coe_int]
  rw [hcast, normZ]
  push_cast
  nlinarith

lemma norm_toComplex (x : EisensteinInt) : ‖toComplex x‖ = Real.sqrt (normNat x) := by
  rw [Complex.norm_def, normSq_toComplex]

lemma toComplex_injective : Function.Injective toComplex := by
  intro x y h
  have h0 : toComplex (x - y) = 0 := by rw [map_sub, h, sub_self]
  have hN : (normNat (x - y) : ℝ) = 0 := by rw [← normSq_toComplex, h0, map_zero]
  have hN' : normNat (x - y) = 0 := Nat.cast_eq_zero.mp hN
  exact sub_eq_zero.mp (normNat_eq_zero.mp hN')

/-! ### Euclidean domain structure -/

/-- Nearest integer to `u / d` for `d > 0`, satisfying `|2 (u - q d)| ≤ d`. -/
def roundDiv (u d : ℤ) : ℤ := (2 * u + d) / (2 * d)

lemma roundDiv_rem_bound (u : ℤ) {d : ℤ} (hd : 0 < d) :
    2 * |u - roundDiv u d * d| ≤ d := by
  unfold roundDiv
  set q := (2 * u + d) / (2 * d)
  set r := (2 * u + d) % (2 * d)
  have hdiv : r + 2 * d * q = 2 * u + d := Int.emod_add_mul_ediv (2 * u + d) (2 * d)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr1 : r < 2 * d := Int.emod_lt_of_pos _ (by omega)
  have habs : -d ≤ 2 * (u - q * d) ∧ 2 * (u - q * d) ≤ d := by
    constructor <;> linarith
  have : |2 * (u - q * d)| ≤ d := abs_le.mpr habs
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2)] at this
  exact this

/-- Euclidean quotient on `EisensteinInt`. -/
def ediv (x y : EisensteinInt) : EisensteinInt :=
  if y = 0 then 0
  else
    let p := x * conj y
    let d := normZ y
    ⟨roundDiv p.a d, roundDiv p.b d⟩

/-- Euclidean remainder on `EisensteinInt`. -/
def emod (x y : EisensteinInt) : EisensteinInt := x - y * ediv x y

lemma normNat_emod_lt (x : EisensteinInt) {y : EisensteinInt} (hy : y ≠ 0) :
    normNat (emod x y) < normNat y := by
  have hd_pos : 0 < normZ y := by
    have h := normNat_pos hy
    rw [← normNat_coe_int]
    exact Int.natCast_pos.mpr h
  set d := normZ y
  set p := x * conj y
  set q : EisensteinInt := ⟨roundDiv p.a d, roundDiv p.b d⟩
  have hediv : ediv x y = q := by simp [ediv, hy, q, p, d]
  have hrem : emod x y * conj y = ⟨p.a - q.a * d, p.b - q.b * d⟩ := by
    rw [emod, hediv, sub_mul, mul_assoc, mul_comm q (conj y), ← mul_assoc, mul_conj]
    ext <;> simp [p, d, q] <;> ring
  have h1 : 2 * |p.a - q.a * d| ≤ d := roundDiv_rem_bound p.a hd_pos
  have h2 : 2 * |p.b - q.b * d| ≤ d := roundDiv_rem_bound p.b hd_pos
  have hsq1 : 4 * (p.a - q.a * d) ^ 2 ≤ d ^ 2 := by
    have := sq_le_sq.mpr (show |2 * (p.a - q.a * d)| ≤ |d| by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2), abs_of_pos hd_pos]; exact h1)
    linarith
  have hsq2 : 4 * (p.b - q.b * d) ^ 2 ≤ d ^ 2 := by
    have := sq_le_sq.mpr (show |2 * (p.b - q.b * d)| ≤ |d| by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2), abs_of_pos hd_pos]; exact h2)
    linarith
  have hcross : 4 * |p.a - q.a * d| * |p.b - q.b * d| ≤ d ^ 2 := by
    nlinarith [abs_nonneg (p.a - q.a * d), abs_nonneg (p.b - q.b * d)]
  have hprod : 4 * normZ (emod x y * conj y) ≤ 3 * d ^ 2 := by
    rw [hrem, normZ]
    dsimp
    have habs : -(p.a - q.a * d) * (p.b - q.b * d) ≤ |p.a - q.a * d| * |p.b - q.b * d| := by
      have : -((p.a - q.a * d) * (p.b - q.b * d)) ≤ |(p.a - q.a * d) * (p.b - q.b * d)| :=
        neg_le_abs _
      rw [abs_mul] at this
      linarith
    linarith
  have hmul : normZ (emod x y) * d < d * d := by
    have : normZ (emod x y * conj y) = normZ (emod x y) * d := by
      rw [normZ_mul, normZ_conj]
    nlinarith
  have hlt : normZ (emod x y) < d := lt_of_mul_lt_mul_right hmul (le_of_lt hd_pos)
  have : (normNat (emod x y) : ℤ) < (normNat y : ℤ) := by
    simpa [normNat_coe_int] using hlt
  exact Int.ofNat_lt.mp this

instance : EuclideanDomain EisensteinInt where
  quotient := ediv
  quotient_zero x := by simp [ediv]
  remainder := emod
  quotient_mul_add_remainder_eq x y := by simp [emod]
  r x y := normNat x < normNat y
  r_wellFounded := InvImage.wf normNat wellFounded_lt
  remainder_lt x y hy := normNat_emod_lt x hy
  mul_left_not_lt x y hy := by
    show ¬ normNat (x * y) < normNat x
    rw [normNat_mul, not_lt]
    exact Nat.le_mul_of_pos_right _ (normNat_pos hy)

instance : StrongNormalizationMonoid EisensteinInt :=
  UniqueFactorizationMonoid.strongNormalizationMonoid

/-! ### Units and primary elements -/

lemma isUnit_iff_normNat_eq_one {x : EisensteinInt} : IsUnit x ↔ normNat x = 1 := by
  constructor
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    have h : normNat u * normNat v = 1 := by rw [← normNat_mul, huv, normNat_one]
    exact Nat.eq_one_of_mul_eq_one_right h
  · intro h
    rw [isUnit_iff_exists_inv]
    refine ⟨conj x, ?_⟩
    rw [mul_conj, ← normNat_coe_int, h]
    simp

/-- The finite set of all six units of `ℤ[ω]`. -/
def units6 : Finset EisensteinInt :=
  {1, -1, omega, -omega, omega ^ 2, -(omega ^ 2)}

lemma card_units6 : units6.card = 6 := by decide

lemma mem_units6_iff {x : EisensteinInt} : x ∈ units6 ↔ IsUnit x := by
  rw [isUnit_iff_normNat_eq_one]
  constructor
  · intro hx
    simp only [units6, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro hN
    have hZ : normZ x = 1 := by rw [← normNat_coe_int, hN]; rfl
    have h4a := four_mul_normZ' x
    have h4b := four_mul_normZ x
    have ha_sq : x.a ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * x.b - x.a)]
    have hb_sq : x.b ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * x.a - x.b)]
    have ha_abs : -1 ≤ x.a ∧ x.a ≤ 1 := by
      constructor <;> nlinarith
    have hb_abs : -1 ≤ x.b ∧ x.b ≤ 1 := by
      constructor <;> nlinarith
    have ha : x.a = -1 ∨ x.a = 0 ∨ x.a = 1 := by omega
    have hb : x.b = -1 ∨ x.b = 0 ∨ x.b = 1 := by omega
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
    · have hx : x = omega ^ 2 := by ext <;> simp [ha, hb, omega, sq]
      simp [units6, hx]
    · have hx : x = -1 := by ext <;> simp [ha, hb]
      simp [units6, hx]
    · exfalso; unfold normZ at hZ; nlinarith
    · have hx : x = -omega := by ext <;> simp [ha, hb, omega]
      simp [units6, hx]
    · exfalso; unfold normZ at hZ; nlinarith
    · have hx : x = omega := by ext <;> simp [ha, hb, omega]
      simp [units6, hx]
    · exfalso; unfold normZ at hZ; nlinarith
    · have hx : x = 1 := by ext <;> simp [ha, hb]
      simp [units6, hx]
    · have hx : x = -(omega ^ 2) := by ext <;> simp [ha, hb, omega, sq]
      simp [units6, hx]

/-- An Eisenstein integer `n` is *primary* if `n ≡ 1 (mod 3)`. -/
def IsPrimary (n : EisensteinInt) : Prop := (3 : EisensteinInt) ∣ (n - 1)

lemma isPrimary_iff_mod (n : EisensteinInt) :
    IsPrimary n ↔ n.a % 3 = 1 ∧ n.b % 3 = 0 := by
  constructor
  · rintro ⟨k, hk⟩
    have ha : n.a - 1 = 3 * k.a := by
      have := congrArg a hk
      simpa using this
    have hb : n.b = 3 * k.b := by
      have := congrArg b hk
      simpa using this
    omega
  · rintro ⟨ha, hb⟩
    refine ⟨⟨(n.a - 1) / 3, n.b / 3⟩, ?_⟩
    ext
    · change n.a - 1 = 3 * ((n.a - 1) / 3) - 0 * (n.b / 3); omega
    · change n.b - 0 = 3 * (n.b / 3) + 0 * ((n.a - 1) / 3) - 0 * (n.b / 3); omega

lemma isPrimary_one : IsPrimary 1 := ⟨0, by simp⟩

lemma IsPrimary.mul {x y : EisensteinInt} (hx : IsPrimary x) (hy : IsPrimary y) :
    IsPrimary (x * y) := by
  rcases hx with ⟨u, hu⟩
  rcases hy with ⟨v, hv⟩
  refine ⟨u * y + v, ?_⟩
  linear_combination hu * y + hv

lemma IsPrimary.ne_zero {x : EisensteinInt} (hx : IsPrimary x) : x ≠ 0 := by
  rw [isPrimary_iff_mod] at hx
  intro h; rw [h] at hx; simp at hx

lemma lam_dvd_iff (x : EisensteinInt) : lam ∣ x ↔ (x.a + x.b) % 3 = 0 := by
  constructor
  · rintro ⟨k, hk⟩
    have ha : x.a = k.a - 2 * k.b := by
      have := congrArg a hk
      simpa [lam] using this
    have hb : x.b = 2 * k.a - k.b := by
      have := congrArg b hk
      simp [lam] at this
      linarith
    omega
  · intro h
    let m : ℤ := (x.a + x.b) / 3
    have hm : x.a + x.b = 3 * m := by omega
    refine ⟨⟨2 * m - x.a, m - x.a⟩, ?_⟩
    ext <;> simp [lam] <;> linarith

lemma not_lam_dvd_iff_norm_not_dvd_three (x : EisensteinInt) :
    ¬ lam ∣ x ↔ ¬ 3 ∣ normNat x := by
  rw [lam_dvd_iff]
  have hcast : (normNat x : ℤ) = x.a ^ 2 - x.a * x.b + x.b ^ 2 := normNat_coe_int x
  have hsq_eq : x.a ^ 2 - x.a * x.b + x.b ^ 2 = (x.a + x.b) ^ 2 - 3 * (x.a * x.b) := by ring
  constructor
  · intro h hdvd
    apply h
    have h3 : (3 : ℤ) ∣ (normNat x : ℤ) := Int.ofNat_dvd.mpr hdvd
    rw [hcast, hsq_eq] at h3
    have h3s : (3 : ℤ) ∣ (x.a + x.b) ^ 2 := by
      rcases h3 with ⟨k, hk⟩
      exact ⟨k + x.a * x.b, by linarith⟩
    rcases h3s with ⟨t, ht⟩
    let q : ℤ := (x.a + x.b) / 3
    let r : ℤ := (x.a + x.b) % 3
    have hqr : x.a + x.b = 3 * q + r := by omega
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr with hr | hr | hr
    · exact hr
    · exfalso; rw [hqr, hr] at ht
      have h1 : 3 * (3 * q ^ 2 + 2 * q) + 1 = 3 * t := by linarith [show (3 * q + 1) ^ 2 = 3 * (3 * q ^ 2 + 2 * q) + 1 by ring]
      omega
    · exfalso; rw [hqr, hr] at ht
      have h1 : 3 * (3 * q ^ 2 + 4 * q + 1) + 1 = 3 * t := by linarith [show (3 * q + 2) ^ 2 = 3 * (3 * q ^ 2 + 4 * q + 1) + 1 by ring]
      omega
  · intro h h0
    apply h
    have h3 : (3 : ℤ) ∣ (normNat x : ℤ) := by
      rw [hcast, hsq_eq]
      have hdiv : (3 : ℤ) ∣ (x.a + x.b) := Int.dvd_of_emod_eq_zero h0
      exact dvd_sub (dvd_pow hdiv (by norm_num)) (dvd_mul_right 3 _)
    exact Int.ofNat_dvd.mp h3

lemma IsPrimary.not_lam_dvd {x : EisensteinInt} (hx : IsPrimary x) : ¬ lam ∣ x := by
  rw [isPrimary_iff_mod] at hx
  rw [lam_dvd_iff]
  omega

/-- Every Eisenstein integer not divisible by `λ` has a unique unit multiple that is primary. -/
theorem existsUnique_unit_mul_isPrimary {x : EisensteinInt} (hx : ¬ lam ∣ x) :
    ∃! u : EisensteinInt, IsUnit u ∧ IsPrimary (u * x) := by
  rw [lam_dvd_iff] at hx
  have hmod_a := Int.emod_nonneg x.a (by norm_num : (3 : ℤ) ≠ 0)
  have hmod_a' := Int.emod_lt_of_pos x.a (by norm_num : (0 : ℤ) < 3)
  have hmod_b := Int.emod_nonneg x.b (by norm_num : (3 : ℤ) ≠ 0)
  have hmod_b' := Int.emod_lt_of_pos x.b (by norm_num : (0 : ℤ) < 3)
  have hsq_omega : omega ^ 2 = ⟨-1, -1⟩ := by ext <;> simp [sq, omega]
  have hex : ∃ u ∈ units6, IsPrimary (u * x) := by
    have h1 : x.a % 3 = 0 ∨ x.a % 3 = 1 ∨ x.a % 3 = 2 := by omega
    have h2 : x.b % 3 = 0 ∨ x.b % 3 = 1 ∨ x.b % 3 = 2 := by omega
    rcases h1 with ha | ha | ha <;> rcases h2 with hb | hb | hb
    · omega
    · refine ⟨omega ^ 2, by simp [units6], ?_⟩
      rw [isPrimary_iff_mod, hsq_omega]
      have ha' : ((⟨-1, -1⟩ : EisensteinInt) * x).a = x.b - x.a := by simp [mul_a]; ring
      have hb' : ((⟨-1, -1⟩ : EisensteinInt) * x).b = -x.a := by simp [mul_b]
      rw [ha', hb']; omega
    · refine ⟨-(omega ^ 2), by simp [units6], ?_⟩
      rw [isPrimary_iff_mod, hsq_omega]
      have ha' : (-(⟨-1, -1⟩ : EisensteinInt) * x).a = x.a - x.b := by simp [mul_a, neg_a]; ring
      have hb' : (-(⟨-1, -1⟩ : EisensteinInt) * x).b = x.a := by simp [mul_b, neg_b]
      rw [ha', hb']; omega
    · refine ⟨1, by simp [units6], ?_⟩
      rw [isPrimary_iff_mod]; simp; omega
    · refine ⟨-omega, by simp [units6], ?_⟩
      rw [isPrimary_iff_mod]; simp [omega]; omega
    · omega
    · refine ⟨-1, by simp [units6], ?_⟩
      rw [isPrimary_iff_mod]; simp; omega
    · omega
    · refine ⟨omega, by simp [units6], ?_⟩
      rw [isPrimary_iff_mod]; simp [omega]; omega
  rcases hex with ⟨u, hu, hpu⟩
  refine ⟨u, ⟨mem_units6_iff.mp hu, hpu⟩, ?_⟩
  rintro v ⟨hv, hpv⟩
  have hv6 : v ∈ units6 := mem_units6_iff.mpr hv
  have hsub : (3 : EisensteinInt) ∣ (u - v) * x := by
    have h1 : (3 : EisensteinInt) ∣ u * x - 1 := hpu
    have h2 : (3 : EisensteinInt) ∣ v * x - 1 := hpv
    have h3 : (u - v) * x = (u * x - 1) - (v * x - 1) := by ring
    rw [h3]
    exact dvd_sub h1 h2
  rcases hsub with ⟨k, hk⟩
  have hka : ((u - v) * x).a = 3 * k.a := by
    have := congrArg a hk; simpa using this
  have hkb : ((u - v) * x).b = 3 * k.b := by
    have := congrArg b hk; simpa using this
  simp only [units6, mem_insert, mem_singleton] at hu hv6
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hv6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (exfalso; simp only [sub_a, sub_b, mul_a, mul_b, neg_a, neg_b, one_a, one_b,
        sq, omega_a, omega_b] at hka hkb; omega)

/-- Canonical primary generator of the ideal `(x)` when `λ ∤ x`, and `0` otherwise. -/
def primaryGen (x : EisensteinInt) : EisensteinInt :=
  if hx : ¬ lam ∣ x then (existsUnique_unit_mul_isPrimary hx).choose * x else 0

lemma isPrimary_primaryGen {x : EisensteinInt} (hx : ¬ lam ∣ x) :
    IsPrimary (primaryGen x) := by
  simp only [primaryGen, dif_pos hx]
  exact (existsUnique_unit_mul_isPrimary hx).choose_spec.1.2

lemma associated_primaryGen {x : EisensteinInt} (hx : ¬ lam ∣ x) :
    Associated (primaryGen x) x := by
  simp only [primaryGen, dif_pos hx]
  have hu := (existsUnique_unit_mul_isPrimary hx).choose_spec.1.1
  rcases hu with ⟨u, hu⟩
  refine ⟨u⁻¹, ?_⟩
  rw [← hu, mul_right_comm, Units.mul_inv, one_mul]

lemma primaryGen_eq_self {x : EisensteinInt} (hx : IsPrimary x) :
    primaryGen x = x := by
  have hnl := hx.not_lam_dvd
  simp only [primaryGen, dif_pos hnl]
  have huniq := (existsUnique_unit_mul_isPrimary hnl).choose_spec.2 1 ⟨isUnit_one, by simpa using hx⟩
  rw [← huniq, one_mul]

lemma primaryGen_eq_of_associated {x y : EisensteinInt} (hx : ¬ lam ∣ x) (hxy : Associated x y) :
    primaryGen x = primaryGen y := by
  have hy : ¬ lam ∣ y := fun h => hx (hxy.dvd_iff_dvd_right.mpr h)
  have hpx := isPrimary_primaryGen hx
  have hpy := isPrimary_primaryGen hy
  have hass : Associated (primaryGen x) (primaryGen y) :=
    (associated_primaryGen hx).trans (hxy.trans (associated_primaryGen hy).symm)
  rcases hass with ⟨u, hu⟩
  have h1 := (existsUnique_unit_mul_isPrimary hpx.not_lam_dvd).choose_spec.2
    (u : EisensteinInt) ⟨u.isUnit, by rw [mul_comm, hu]; exact hpy⟩
  have h2 := (existsUnique_unit_mul_isPrimary hpx.not_lam_dvd).choose_spec.2
    1 ⟨isUnit_one, by simpa using hpx⟩
  have hu1 : (u : EisensteinInt) = 1 := h1.trans h2.symm
  rw [← hu, hu1, mul_one]

/-! ### Bounded-norm finite sets and lattice counting -/

/-- All Eisenstein integers with `normNat x ≤ M`. -/
def closedBallFinset (M : ℕ) : Finset EisensteinInt :=
  let B : ℤ := ((Nat.sqrt (4 * M / 3) + 1 : ℕ) : ℤ)
  ((Finset.Icc (-B) B) ×ˢ (Finset.Icc (-B) B)).image (fun p => ⟨p.1, p.2⟩)
    |>.filter (fun x => normNat x ≤ M)

lemma mem_closedBallFinset {M : ℕ} {x : EisensteinInt} :
    x ∈ closedBallFinset M ↔ normNat x ≤ M := by
  unfold closedBallFinset
  simp only [mem_filter, mem_image, mem_product, mem_Icc, Prod.exists, and_iff_right_iff_imp]
  intro hN
  refine ⟨x.a, x.b, ?_, rfl⟩
  have h4a := four_mul_normZ' x
  have h4b := four_mul_normZ x
  have hZ : normZ x ≤ (M : ℤ) := by rw [← normNat_coe_int]; exact Int.ofNat_le.mpr hN
  have ha2 : 3 * x.a ^ 2 ≤ 4 * (M : ℤ) := by nlinarith [sq_nonneg (2 * x.b - x.a)]
  have hb2 : 3 * x.b ^ 2 ≤ 4 * (M : ℤ) := by nlinarith [sq_nonneg (2 * x.a - x.b)]
  have hbound : ∀ t : ℤ, 3 * t ^ 2 ≤ 4 * (M : ℤ) →
      -(((Nat.sqrt (4 * M / 3) + 1 : ℕ) : ℤ)) ≤ t ∧
      t ≤ ((Nat.sqrt (4 * M / 3) + 1 : ℕ) : ℤ) := by
    intro t ht
    have ht_nat : t.natAbs ^ 2 ≤ 4 * M / 3 := by
      have h1 : 3 * t.natAbs ^ 2 ≤ 4 * M := by
        zify; rw [sq_abs]; exact ht
      omega
    have hlt : t.natAbs < Nat.sqrt (4 * M / 3) + 1 :=
      Nat.lt_succ_of_le (Nat.le_sqrt.mpr (by simpa [sq] using ht_nat))
    have hle : (t.natAbs : ℤ) ≤ ((Nat.sqrt (4 * M / 3) + 1 : ℕ) : ℤ) := by exact_mod_cast hlt.le
    exact abs_le.mp (by simpa using hle)
  exact ⟨hbound x.a ha2, hbound x.b hb2⟩

/-- Nonzero Eisenstein integers with `0 < normNat x ≤ M`. -/
def ballFinset (M : ℕ) : Finset EisensteinInt :=
  (closedBallFinset M).erase 0

lemma mem_ballFinset {M : ℕ} {x : EisensteinInt} :
    x ∈ ballFinset M ↔ 0 < normNat x ∧ normNat x ≤ M := by
  simp only [ballFinset, mem_erase, mem_closedBallFinset, ne_eq]
  constructor
  · rintro ⟨hx0, hle⟩; exact ⟨normNat_pos hx0, hle⟩
  · rintro ⟨hpos, hle⟩; exact ⟨fun h => by rw [h, normNat_zero] at hpos; exact lt_irrefl 0 hpos, hle⟩

/-- Explicit linear upper bound `# {0 < N(x) ≤ M} ≤ 25 * M` for `M ≥ 1`. -/
lemma card_ballFinset_le {M : ℕ} (hM : 1 ≤ M) : (ballFinset M).card ≤ 25 * M := by
  have hsub : ballFinset M ⊆ closedBallFinset M := erase_subset 0 _
  set s := Nat.sqrt (4 * M / 3)
  set B : ℤ := ((s + 1 : ℕ) : ℤ)
  have hcard1 : (closedBallFinset M).card ≤ (2 * (s + 1) + 1) ^ 2 := by
    change (((Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).image (fun p => (⟨p.1, p.2⟩ : EisensteinInt))).filter
      (fun x => normNat x ≤ M)).card ≤ (2 * (s + 1) + 1) ^ 2
    calc (((Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).image (fun p => (⟨p.1, p.2⟩ : EisensteinInt))).filter
            (fun x => normNat x ≤ M)).card
        ≤ ((Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).image (fun p => (⟨p.1, p.2⟩ : EisensteinInt))).card :=
          card_filter_le _ _
      _ ≤ (Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).card := card_image_le
      _ = (2 * (s + 1) + 1) ^ 2 := by
          rw [card_product, Int.card_Icc, sq]
          have hB : (B + 1 - -B).toNat = 2 * (s + 1) + 1 := by
            have : B + 1 - -B = ((2 * (s + 1) + 1 : ℕ) : ℤ) := by push_cast [B]; ring
            rw [this, Int.toNat_natCast]
          rw [hB]
  have hs_sq : s * s ≤ 4 * M / 3 := Nat.sqrt_le (4 * M / 3)
  have h3s : 3 * s ^ 2 ≤ 4 * M := by rw [sq]; omega
  have h1 : (2 * (s + 1) + 1) ^ 2 ≤ 25 * M := by
    by_cases hM1 : M = 1
    · subst hM1; norm_num [s]
    · by_cases hM2 : M = 2
      · subst hM2; norm_num [s]
      · have hM3 : 3 ≤ M := by omega
        have h6s : 6 * s ≤ 4 * M + 3 := by
          have : 2 * s ≤ s ^ 2 + 1 := by
            rcases s with _ | s'
            · omega
            · nlinarith
          omega
        nlinarith
  exact (card_le_card hsub).trans (hcard1.trans h1)

/-! ### Ideal arithmetic on primary elements -/

/-- All primary divisors of a nonzero Eisenstein integer `n`. -/
def primaryDivisors (n : EisensteinInt) : Finset EisensteinInt :=
  (ballFinset (normNat n)).filter (fun d => IsPrimary d ∧ d ∣ n)

lemma mem_primaryDivisors {n d : EisensteinInt} (hn : n ≠ 0) :
    d ∈ primaryDivisors n ↔ IsPrimary d ∧ d ∣ n := by
  simp only [primaryDivisors, mem_filter, mem_ballFinset]
  constructor
  · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨normNat_pos h1.ne_zero, ?_⟩, h1, h2⟩
    rcases h2 with ⟨c, rfl⟩
    have hc : c ≠ 0 := right_ne_zero_of_mul hn
    rw [normNat_mul]
    exact Nat.le_mul_of_pos_right _ (normNat_pos hc)

/-- Number of nonzero integral ideal divisors of `(n)` (counted by primary generators). -/
def tauDiv (n : EisensteinInt) : ℕ := (primaryDivisors n).card

/-- Predicate for squarefree primary elements. -/
def IsSquarefreePrimary (n : EisensteinInt) : Prop := IsPrimary n ∧ Squarefree n

/-- The number of distinct prime ideal divisors of a nonzero `n`, via `UniqueFactorizationMonoid`. -/
def omegaPrimeCount (n : EisensteinInt) : ℕ :=
  (UniqueFactorizationMonoid.normalizedFactors n).toFinset.card

/-- Ideal Möbius function on primary elements: `(-1)^(ω(n))` if squarefree primary, `0` otherwise. -/
def mu (n : EisensteinInt) : ℤ :=
  if IsSquarefreePrimary n then (-1 : ℤ) ^ omegaPrimeCount n else 0

lemma mu_one : mu 1 = 1 := by
  simp [mu, IsSquarefreePrimary, isPrimary_one, omegaPrimeCount]

lemma abs_mu_le_one (n : EisensteinInt) : |mu n| ≤ 1 := by
  unfold mu
  split_ifs <;> simp

lemma squarefree_mul_iff_of_isCoprime {a b : EisensteinInt} (hcop : IsCoprime a b) :
    Squarefree (a * b) ↔ Squarefree a ∧ Squarefree b := by
  constructor
  · intro hab
    exact ⟨fun x hx => hab x (dvd_mul_of_dvd_left hx b),
      fun x hx => hab x (dvd_mul_of_dvd_right hx a)⟩
  · rintro ⟨ha, hb⟩ x hx
    by_contra hnu
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hx
      have h0 : a * b = 0 := zero_dvd_iff.mp hx
      rcases mul_eq_zero.mp h0 with rfl | rfl
      · exact not_isUnit_zero (ha 0 (by simp))
      · exact not_isUnit_zero (hb 0 (by simp))
    obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hx0
    have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
    have hp2 : p * p ∣ a * b := (mul_dvd_mul hp_dvd hp_dvd).trans hx
    rcases hp_prime.dvd_or_dvd ((dvd_mul_right p p).trans hp2) with hpa | hpb
    · have hnpb : ¬ p ∣ b := fun hpb => hp_prime.not_unit (hcop.isUnit_of_dvd' hpa hpb)
      have hcop_p2_b : IsCoprime (p * p) b :=
        (hp_prime.coprime_iff_not_dvd.mpr hnpb).mul_left (hp_prime.coprime_iff_not_dvd.mpr hnpb)
      exact hp_prime.not_unit (ha p (hcop_p2_b.dvd_of_dvd_mul_right hp2))
    · have hnpa : ¬ p ∣ a := fun hpa => hp_prime.not_unit (hcop.isUnit_of_dvd' hpa hpb)
      have hcop_p2_a : IsCoprime (p * p) a :=
        (hp_prime.coprime_iff_not_dvd.mpr hnpa).mul_left (hp_prime.coprime_iff_not_dvd.mpr hnpa)
      exact hp_prime.not_unit (hb p (hcop_p2_a.dvd_of_dvd_mul_left hp2))

lemma mu_mul_of_coprime {a b : EisensteinInt} (ha : IsPrimary a) (hb : IsPrimary b)
    (hcop : IsCoprime a b) : mu (a * b) = mu a * mu b := by
  by_cases hsa : Squarefree a <;> by_cases hsb : Squarefree b
  · have hsab : Squarefree (a * b) := (squarefree_mul_iff_of_isCoprime hcop).mpr ⟨hsa, hsb⟩
    have hab : IsPrimary (a * b) := ha.mul hb
    simp only [mu, IsSquarefreePrimary, ha, hb, hab, hsa, hsb, hsab, and_self, ↓reduceIte, ← pow_add]
    congr 1
    unfold omegaPrimeCount
    rw [UniqueFactorizationMonoid.normalizedFactors_mul ha.ne_zero hb.ne_zero,
      Multiset.toFinset_add, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro p hpa hpb
    rw [Multiset.mem_toFinset] at hpa hpb
    have hp_prime : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hpa
    have hdvd_a : p ∣ a := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hpa
    have hdvd_b : p ∣ b := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hpb
    exact hp_prime.not_unit (hcop.isUnit_of_dvd' hdvd_a hdvd_b)
  · have hnsab : ¬ Squarefree (a * b) := fun h => hsb ((squarefree_mul_iff_of_isCoprime hcop).mp h).2
    simp [mu, IsSquarefreePrimary, hsb, hnsab]
  · have hnsab : ¬ Squarefree (a * b) := fun h => hsa ((squarefree_mul_iff_of_isCoprime hcop).mp h).1
    simp [mu, IsSquarefreePrimary, hsa, hnsab]
  · have hnsab : ¬ Squarefree (a * b) := fun h => hsa ((squarefree_mul_iff_of_isCoprime hcop).mp h).1
    simp [mu, IsSquarefreePrimary, hsa, hnsab]

lemma mu_prime {p : EisensteinInt} (hp : IsPrimary p) (hprime : Prime p) : mu p = -1 := by
  have hsq : Squarefree p := hprime.squarefree
  simp only [mu, IsSquarefreePrimary, hp, hsq, and_self, ↓reduceIte, omegaPrimeCount]
  have hnf : UniqueFactorizationMonoid.normalizedFactors p = {normalize p} :=
    UniqueFactorizationMonoid.normalizedFactors_irreducible hprime.irreducible
  rw [hnf]
  simp

/-- Coprimality to a finite set `S` of excluded primes. -/
def CoprimeToS (S : Finset EisensteinInt) (n : EisensteinInt) : Prop :=
  ∀ p ∈ S, ¬ p ∣ n

/-! ### Reciprocal-norm and zeta(2) bounds -/

private lemma sum_Ico_sub_telescope (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.le_zero.mp hab
    subst ha; simp
  | succ m ih =>
    by_cases h : a ≤ m
    · rw [Finset.sum_Ico_succ_top h, ih h]; ring
    · have ha : a = m + 1 := by omega
      subst ha; simp

/-- The sum `∑_{0 < N(x) ≤ M} 1 / N(x)` is bounded by `25 * (1 + log M)` for `M ≥ 1`. -/
lemma sum_inv_norm_le {M : ℕ} (hM : 1 ≤ M) :
    ∑ x ∈ ballFinset M, ((normNat x : ℝ)⁻¹) ≤ 25 * (1 + Real.log M) := by
  let c : ℕ → ℕ := fun k => ((ballFinset M).filter (fun x => normNat x = k)).card
  have hsum : ∑ x ∈ ballFinset M, ((normNat x : ℝ)⁻¹) =
      ∑ k ∈ Finset.Icc 1 M, (c k : ℝ) * (k : ℝ)⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := normNat) (t := Finset.Icc 1 M)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2])]
      simp [c]
    · intro x hx
      rw [mem_ballFinset] at hx
      exact mem_Icc.mpr ⟨hx.1, hx.2⟩
  rw [hsum]
  let S : ℕ → ℝ := fun k => ((ballFinset k).card : ℝ)
  have hS0 : S 0 = 0 := by
    have hempty : ballFinset 0 = ∅ := by
      ext x; simp only [mem_ballFinset, notMem_empty, iff_false]; omega
    dsimp only [S]
    rw [hempty]
    simp
  have hS_step : ∀ k ∈ Finset.Icc 1 M, (c k : ℝ) = S k - S (k - 1) := by
    intro k hk
    rw [mem_Icc] at hk
    have hdisj : Disjoint (ballFinset (k - 1)) ((ballFinset M).filter (fun x => normNat x = k)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [mem_ballFinset] at hx1
      rw [mem_filter] at hx2
      omega
    have hunion : ballFinset k =
        ballFinset (k - 1) ∪ (ballFinset M).filter (fun x => normNat x = k) := by
      ext x
      simp only [mem_union, mem_ballFinset, mem_filter]
      constructor
      · intro ⟨hpos, hle⟩
        by_cases hlt : normNat x ≤ k - 1
        · exact Or.inl ⟨hpos, hlt⟩
        · exact Or.inr ⟨⟨hpos, by omega⟩, by omega⟩
      · rintro (⟨hpos, hle⟩ | ⟨⟨hpos, _⟩, heq⟩)
        · exact ⟨hpos, by omega⟩
        · exact ⟨hpos, by omega⟩
    have hcard : (ballFinset k).card = (ballFinset (k - 1)).card + c k := by
      rw [hunion, card_union_of_disjoint hdisj]
    have hcast : S k = S (k - 1) + (c k : ℝ) := by dsimp only [S]; exact_mod_cast hcard
    linarith
  have hS_le : ∀ k : ℕ, 1 ≤ k → S k ≤ 25 * (k : ℝ) := fun k hk => by
    have := card_ballFinset_le hk
    dsimp only [S]
    exact_mod_cast this
  have hab : ∑ k ∈ Finset.Icc 1 M, (c k : ℝ) * (k : ℝ)⁻¹ =
      S M / (M : ℝ) + ∑ k ∈ Finset.Ico 1 M, S k * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) := by
    rw [Finset.sum_congr rfl (fun k hk => by rw [hS_step k hk])]
    clear hS_step hS_le hsum
    induction M with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp [hS0]
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
            Finset.sum_Ico_succ_top hm1, ih hm1]
        simp only [Nat.add_sub_cancel]
        ring
  rw [hab]
  have hterm1 : S M / (M : ℝ) ≤ 25 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
    exact hS_le M hM
  have hterm2 : ∑ k ∈ Finset.Ico 1 M, S k * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) ≤
      25 * Real.log M := by
    calc ∑ k ∈ Finset.Ico 1 M, S k * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹)
        ≤ ∑ k ∈ Finset.Ico 1 M, (25 * (k : ℝ)) * ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [mem_Ico] at hk
          refine mul_le_mul_of_nonneg_right (hS_le k hk.1) ?_
          have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
          exact sub_nonneg.mpr (inv_anti₀ hkpos (by exact_mod_cast Nat.le_succ k))
      _ = 25 * ∑ k ∈ Finset.Ico 1 M, (((k + 1 : ℕ) : ℝ)⁻¹) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [mem_Ico] at hk
          have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast
          field_simp
          ring
      _ ≤ 25 * Real.log M := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have hstep : ∀ k : ℕ, 1 ≤ k →
              (((k + 1 : ℕ) : ℝ)⁻¹) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
            intro k hk
            have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
            have hk1pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
            rw [← Real.log_div hk1pos.ne' hkpos.ne']
            have hinv : (1 : ℝ) - ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
                Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
              have h := Real.one_sub_inv_le_log_of_pos (div_pos hk1pos hkpos)
              simpa [inv_div] using h
            have heq : (1 : ℝ) - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = (((k + 1 : ℕ) : ℝ)⁻¹) := by
              push_cast; field_simp; ring
            linarith
          calc ∑ k ∈ Finset.Ico 1 M, (((k + 1 : ℕ) : ℝ)⁻¹)
              ≤ ∑ k ∈ Finset.Ico 1 M, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) :=
                Finset.sum_le_sum fun k hk => hstep k (mem_Ico.mp hk).1
            _ = Real.log M - Real.log 1 := by
                have htel := sum_Ico_sub_telescope (fun k : ℕ => Real.log (k : ℝ)) hM
                simpa using htel
            _ = Real.log M := by simp
  linarith

private lemma sum_biUnion_le_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
    linarith

/-- Convergence of `∑_{x ≠ 0} 1 / N(x)²` (i.e. `ζ_K(2) < ∞`). -/
lemma summable_inv_norm_sq :
    Summable (fun x : EisensteinInt => if x = 0 then (0 : ℝ) else ((normNat x : ℝ)⁻¹) ^ 2) := by
  refine summable_of_sum_le (c := (100 : ℝ)) (fun x => by split_ifs <;> positivity) fun s => ?_
  by_cases hs : s.Nonempty
  · let M := s.sup normNat
    by_cases hM : M = 0
    · have hzero : ∀ x ∈ s, x = 0 := fun x hx =>
        normNat_eq_zero.mp (Nat.le_zero.mp (hM ▸ Finset.le_sup (f := normNat) hx))
      have : ∑ x ∈ s, (if x = 0 then (0 : ℝ) else ((normNat x : ℝ)⁻¹) ^ 2) = 0 :=
        Finset.sum_eq_zero fun x hx => by simp [hzero x hx]
      linarith
    · have hsub : ∑ x ∈ s, (if x = 0 then (0 : ℝ) else ((normNat x : ℝ)⁻¹) ^ 2) ≤
          ∑ x ∈ ballFinset M, ((normNat x : ℝ)⁻¹) ^ 2 := by
        calc ∑ x ∈ s, (if x = 0 then (0 : ℝ) else ((normNat x : ℝ)⁻¹) ^ 2)
            = ∑ x ∈ s.erase 0, ((normNat x : ℝ)⁻¹) ^ 2 := by
              rw [← Finset.sum_subset (Finset.erase_subset 0 s) (fun x hx hne => by
                have hx0 : x = 0 := by
                  by_contra h
                  exact hne (mem_erase.mpr ⟨h, hx⟩)
                simp [hx0])]
              refine Finset.sum_congr rfl fun x hx => ?_
              rw [if_neg (mem_erase.mp hx).1]
          _ ≤ ∑ x ∈ ballFinset M, ((normNat x : ℝ)⁻¹) ^ 2 := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
              intro x hx
              rw [mem_erase] at hx
              rw [mem_ballFinset]
              exact ⟨normNat_pos hx.1, Finset.le_sup (f := normNat) hx.2⟩
      refine hsub.trans ?_
      let J := Nat.log 2 M + 1
      have hdyad : ballFinset M ⊆ (Finset.range J).biUnion (fun j =>
          (ballFinset (2 ^ (j + 1))).filter (fun x => 2 ^ j ≤ normNat x)) := by
        intro x hx
        rw [mem_ballFinset] at hx
        rw [Finset.mem_biUnion]
        refine ⟨Nat.log 2 (normNat x), Finset.mem_range.mpr ?_, ?_⟩
        · exact Nat.lt_succ_of_le (Nat.log_mono_right hx.2)
        · rw [mem_filter, mem_ballFinset]
          exact ⟨⟨hx.1, le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) (normNat x))⟩,
            Nat.pow_log_le_self 2 hx.1.ne'⟩
      calc ∑ x ∈ ballFinset M, ((normNat x : ℝ)⁻¹) ^ 2
          ≤ ∑ j ∈ Finset.range J,
              ∑ x ∈ (ballFinset (2 ^ (j + 1))).filter (fun x => 2 ^ j ≤ normNat x),
                ((normNat x : ℝ)⁻¹) ^ 2 :=
            (Finset.sum_le_sum_of_subset_of_nonneg hdyad (fun _ _ _ => by positivity)).trans
              (sum_biUnion_le_nonneg _ _ _ (fun _ => by positivity))
        _ ≤ ∑ j ∈ Finset.range J, (25 * (2 ^ (j + 1) : ℝ)) * (((2 ^ j : ℝ)⁻¹) ^ 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            calc ∑ x ∈ (ballFinset (2 ^ (j + 1))).filter (fun x => 2 ^ j ≤ normNat x),
                    ((normNat x : ℝ)⁻¹) ^ 2
                ≤ ∑ _x ∈ (ballFinset (2 ^ (j + 1))).filter (fun x => 2 ^ j ≤ normNat x),
                    (((2 ^ j : ℝ)⁻¹) ^ 2) := by
                  refine Finset.sum_le_sum fun x hx => ?_
                  rw [mem_filter] at hx
                  have hle : (2 ^ j : ℝ) ≤ (normNat x : ℝ) := by exact_mod_cast hx.2
                  have hpos : (0 : ℝ) < 2 ^ j := by positivity
                  exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hpos hle) 2
              _ = (((ballFinset (2 ^ (j + 1))).filter (fun x => 2 ^ j ≤ normNat x)).card : ℝ) *
                    (((2 ^ j : ℝ)⁻¹) ^ 2) := by simp
              _ ≤ (25 * (2 ^ (j + 1) : ℝ)) * (((2 ^ j : ℝ)⁻¹) ^ 2) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  have h1 : ((ballFinset (2 ^ (j + 1))).filter (fun x => 2 ^ j ≤ normNat x)).card ≤
                      25 * 2 ^ (j + 1) :=
                    (card_filter_le _ _).trans
                      (card_ballFinset_le (Nat.one_le_pow (j + 1) 2 (by norm_num)))
                  exact_mod_cast h1
        _ = 50 * ∑ j ∈ Finset.range J, ((1 / 2 : ℝ) ^ j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
            rw [pow_succ, one_div, inv_pow]
            field_simp [h2]
            have hmul : (1 / 2 : ℝ) ^ j * (2 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
            linarith
        _ ≤ 100 := by
            have hgeom : ∑ j ∈ Finset.range J, ((1 / 2 : ℝ) ^ j) ≤ 2 := by
              rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
              have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ J := by positivity
              have hsimp : ((1 / 2 : ℝ) ^ J - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ J) := by
                ring
              rw [hsimp]
              linarith
            linarith
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-! ### Additive characters `eBrief` and `eAdd` -/

/-- The additive character `ĕ(z) = exp(2πi(z + z̄))` of `paper2.tex`. -/
def eBrief (z : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (z + starRingEnd ℂ z))

/-- The additive character `e(z) = exp(4πi Im(z) / √3)` of `paper2.tex`. -/
def eAdd (z : ℂ) : ℂ := Complex.exp (4 * Real.pi * Complex.I * z.im / Real.sqrt 3)

lemma eAdd_zero : eAdd 0 = 1 := by simp [eAdd]

lemma eAdd_add (z w : ℂ) : eAdd (z + w) = eAdd z * eAdd w := by
  simp only [eAdd, Complex.add_im, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma eAdd_neg (z : ℂ) : eAdd (-z) = (eAdd z)⁻¹ := by
  simp only [eAdd, Complex.neg_im, ← Complex.exp_neg]
  congr 1; push_cast; ring

lemma norm_eAdd (z : ℂ) : ‖eAdd z‖ = 1 := by
  unfold eAdd
  rw [Complex.norm_exp]
  have hre : (4 * (Real.pi : ℂ) * Complex.I * (z.im : ℂ) / (Real.sqrt 3 : ℂ)).re = 0 := by
    have : 4 * (Real.pi : ℂ) * Complex.I * (z.im : ℂ) / (Real.sqrt 3 : ℂ) =
        ((4 * Real.pi * z.im / Real.sqrt 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this]
    simp
  rw [hre, Real.exp_zero]

lemma eAdd_eq_eBrief_div_lam (z : ℂ) : eAdd z = eBrief (z / toComplex lam) := by
  unfold eAdd eBrief
  congr 1
  rw [toComplex_lam]
  have hsqrt : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hconj : starRingEnd ℂ (z / (Complex.I * (Real.sqrt 3 : ℂ))) =
      -(starRingEnd ℂ z) / (Complex.I * (Real.sqrt 3 : ℂ)) := by
    rw [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, div_neg, neg_div]
  rw [hconj, ← add_div, ← sub_eq_add_neg, Complex.sub_conj]
  field_simp [hsqrt, Complex.I_ne_zero]
  push_cast
  ring

/-- `eAdd` is trivial on the Eisenstein lattice `𝒪 = ℤ[ω]`. -/
lemma eAdd_toComplex (x : EisensteinInt) : eAdd (toComplex x) = 1 := by
  unfold eAdd
  rw [toComplex_im]
  have hsqrt : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h1 : (4 * (Real.pi : ℂ) * Complex.I * ((x.b : ℝ) * Real.sqrt 3 / 2 : ℝ) /
      (Real.sqrt 3 : ℂ)) = (x.b : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hsqrt]
    ring
  rw [h1, Complex.exp_int_mul_two_pi_mul_I]

end EisensteinInt

end QuasiRiemannHypothesis
