import Std

/-! The divided difference and its diagonal derivative on a finite monomial list.
There are no assumptions about cyclotomic polynomials in these identities. -/

namespace SeedKernel
open Lean.Grind

variable {R : Type u} [CommRing R]

/-- The sum of x^(n-1-i)y^i, i = 0,...,n-1, by adding its last term. -/
def powerKernel (x y : R) : Nat → R
  | 0 => 0
  | n+1 => x * powerKernel x y n + y^n

theorem power_telescopes (x y : R) (n : Nat) :
    (x-y) * powerKernel x y n = x^n-y^n := by
  induction n with
  | zero => simp [powerKernel, Semiring.pow_zero]; grind
  | succ n ih =>
    calc
      _ = x*((x-y)*powerKernel x y n) + (x-y)*y^n := by
        simp only [powerKernel]; grind
      _ = x^(n+1)-y^(n+1) := by rw [ih]; simp only [Semiring.pow_succ]; grind

/-- Formal derivative of a monomial, with no negative powers at n = 0. -/
def derivPower (x : R) : Nat → R
  | 0 => 0
  | n+1 => (@Nat.cast R Semiring.natCast (n+1)) * x^n

theorem power_diagonal (x : R) (n : Nat) :
    powerKernel x x n = derivPower x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [powerKernel, ih, derivPower]
    cases n with
    | zero => simp [Semiring.pow_zero]; grind
    | succ n =>
      simp only [Semiring.natCast_succ, Semiring.pow_succ]
      grind

/-- A polynomial is presented as (coefficient, exponent) pairs; repeats are allowed. -/
def value (x : R) : List (R × Nat) → R
  | [] => 0
  | (a,n)::rest => a*x^n + value x rest

def derivative (x : R) : List (R × Nat) → R
  | [] => 0
  | (a,n)::rest => a*derivPower x n + derivative x rest

def kernel (x y : R) : List (R × Nat) → R
  | [] => 0
  | (a,n)::rest => a*powerKernel x y n + kernel x y rest

theorem divided_difference (p : List (R × Nat)) (x y : R) :
    (x-y)*kernel x y p = value x p - value y p := by
  induction p with
  | nil => simp only [kernel, value]; grind
  | cons pair rest ih =>
    obtain ⟨a,n⟩ := pair
    calc
      _ = a*((x-y)*powerKernel x y n) + (x-y)*kernel x y rest := by
        simp only [kernel]; grind
      _ = _ := by rw [power_telescopes, ih]; simp only [value]; grind

theorem root_diagonal (p : List (R × Nat)) (x : R) :
    kernel x x p = derivative x p := by
  induction p with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨a,n⟩ := pair
    simp only [kernel, derivative, power_diagonal, ih]

/-- At distinct roots over a field the kernel vanishes. -/
theorem root_off_diagonal {F : Type u} [Field F] (p : List (F × Nat))
    (x y : F) (hne : x ≠ y) (hx : value x p = 0) (hy : value y p = 0) :
    kernel x y p = 0 := by
  have hk := divided_difference p x y
  have hn : x-y ≠ 0 := by grind
  have hi := Field.mul_inv_cancel hn
  calc
    _ = (x-y)⁻¹*((x-y)*kernel x y p) := by
      rw [← Semiring.mul_assoc, CommSemiring.mul_comm (x-y)⁻¹, hi, Semiring.one_mul]
    _ = 0 := by rw [hk, hx, hy]; grind

/-- Evaluating the kernel on distinct field roots and multiplying its row by
a weight v_i yields A times the identity when v_i P'(x_i) = A. -/
theorem normalized_kernel {F I : Type u} [Field F] [DecidableEq I]
    (p : List (F × Nat)) (x v : I → F) (A : F)
    (hsep : ∀ i j, i ≠ j → x i ≠ x j)
    (hr : ∀ i, value (x i) p = 0) (hn : ∀ i, v i * derivative (x i) p = A)
    (i j : I) :
    v i * kernel (x i) (x j) p = if i = j then A else 0 := by
  by_cases h : i = j
  · subst j; simp [root_diagonal, hn]
  · rw [ite_eq_right h, root_off_diagonal p _ _ (hsep i j h) (hr i) (hr j), Semiring.mul_zero]

#print axioms normalized_kernel
#print axioms divided_difference
#print axioms root_diagonal
#print axioms root_off_diagonal
end SeedKernel

namespace SeedKernel
open Lean.Grind

variable {R : Type u} [CommRing R]

private def total {T : Type v} (f : T → R) : List T → R
  | [] => 0
  | a::as => f a + total f as

private theorem total_map {T S : Type v} (f : S → R) (g : T → S) (xs : List T) :
    total f (xs.map g) = total (fun a => f (g a)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, total, ih]

private theorem total_mul {T : Type v} (c : R) (f : T → R) (xs : List T) :
    total (fun a => c * f a) xs = c * total f xs := by
  induction xs with
  | nil => simp [total, Semiring.mul_zero]
  | cons x xs ih => simp only [total, ih]; grind

/-- Exponents of the divided difference of X^n as an explicit list. -/
def exponentPairs : Nat → List (Nat × Nat)
  | 0 => []
  | n+1 => (0,n)::(exponentPairs n).map (fun (e,k) => (e+1,k))

private theorem pair_sum (x y : R) (n : Nat) :
    total (fun (e,k) => x^e*y^k) (exponentPairs n) = powerKernel x y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [exponentPairs, total, total_map, powerKernel, Semiring.pow_zero,
      Semiring.one_mul]
    have hm (a : Nat × Nat) : x^(a.1+1)*y^a.2 = x*(x^a.1*y^a.2) := by
      rw [Semiring.pow_succ]; grind
    simp only [hm]
    rw [total_mul, ih]
    grind

private def sign (neg : Bool) : R := if neg then -1 else 1

/-- Gram contributions from the selected pair indexed by (e,k). The right
coordinates are those of the formal conjugate column. The two unused
members at this index are counted separately in the old Gram. -/
private def pairEntry (changed neg : Bool) (x y xc yc v vc : R) (ek : Nat × Nat) : R :=
  let l := xc^ek.2
  let lc := y^ek.2
  let w := v*x^ek.1
  let wc := vc*yc^ek.1
  if changed then (l+sign neg*w)*(lc+sign neg*wc) else l*lc+w*wc

private theorem selected_sum (neg : Bool) (x y xc yc v vc : R) (ks : List (Nat × Nat)) :
    total (pairEntry true neg x y xc yc v vc) ks =
      total (pairEntry false neg x y xc yc v vc) ks +
      sign neg * (v * total (fun (e,k) => x^e*y^k) ks +
        vc * total (fun (e,k) => yc^e*xc^k) ks) := by
  induction ks with
  | nil => simp only [total]; grind
  | cons a ks ih =>
    obtain ⟨e,k⟩ := a
    simp only [total, ih]
    cases neg <;> simp [pairEntry, sign] <;> grind

/-- A list of signed monomial degrees encodes integer coefficients by using
one signed copy per unit of absolute coefficient. Each inner list index is
one pair in its own packet. -/
def signedGram (changed : Bool) (x y xc yc v vc : R) (p : List (Bool × Nat)) : R :=
  total (fun (neg,n) => total (pairEntry changed neg x y xc yc v vc) (exponentPairs n)) p

def signedPolynomial (R : Type u) [CommRing R] (p : List (Bool × Nat)) : List (R × Nat) :=
  p.map (fun (neg,n) => (sign neg,n))

theorem signed_gram_expansion (x y xc yc v vc : R) (p : List (Bool × Nat)) :
    signedGram true x y xc yc v vc p = signedGram false x y xc yc v vc p +
      v*kernel x y (signedPolynomial R p) + vc*kernel yc xc (signedPolynomial R p) := by
  induction p with
  | nil => simp only [signedGram, signedPolynomial, List.map_nil, kernel, total]; grind
  | cons a p ih =>
    obtain ⟨neg,n⟩ := a
    change total _ (exponentPairs n) + signedGram true x y xc yc v vc p = _
    rw [ih, selected_sum neg x y xc yc v vc, pair_sum, pair_sum]
    simp only [signedGram, signedPolynomial, List.map_cons, kernel, total]
    grind

/-- Both root families are indexed by the same columns; in the cyclotomic
application xb_i is conjugate to x_i. Unpaired vectors contribute the same
arbitrary matrix entry before and after replacement. -/
theorem positive_packet_unit_increment {F I : Type u} [Field F] [DecidableEq I]
    (p : List (Bool × Nat)) (x xb v vb : I → F) (A Ab : F)
    (hsep : ∀ i j, i ≠ j → x i ≠ x j) (hsepb : ∀ i j, i ≠ j → xb i ≠ xb j)
    (hr : ∀ i, value (x i) (signedPolynomial F p) = 0)
    (hrb : ∀ i, value (xb i) (signedPolynomial F p) = 0)
    (hn : ∀ i, v i * derivative (x i) (signedPolynomial F p) = A)
    (hnb : ∀ i, vb i * derivative (xb i) (signedPolynomial F p) = Ab)
    (trace_one : A+Ab = 1) (unchanged : I → I → F) (i j : I) :
    unchanged i j + signedGram true (x i) (x j) (xb i) (xb j) (v i) (vb j) p =
      unchanged i j + signedGram false (x i) (x j) (xb i) (xb j) (v i) (vb j) p +
        (if i = j then 1 else 0) := by
  rw [signed_gram_expansion, normalized_kernel _ x v A hsep hr hn,
      normalized_kernel _ xb vb Ab hsepb hrb hnb]
  by_cases h : i = j
  · subst j; simp; grind
  · have h' : j ≠ i := Ne.symm h
    simp only [ite_eq_right h, ite_eq_right h']; grind

#print axioms signed_gram_expansion
#print axioms positive_packet_unit_increment
end SeedKernel
