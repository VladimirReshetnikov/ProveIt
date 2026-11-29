import Lean

/-! Polynomial cancellation for the trigonometric interval test.

`diff h k f x` is the unnormalised `k`-th forward difference of `f` at `x`.
`central h m f x` iterates the unnormalised second difference at `x`, with
nodes `x-h,x,x+h`.  The coefficient list for `eval` is in ascending order.
The coefficient ring is arbitrary. This independent algebraic check uses
Lean's bundled `Lean.Grind.CommRing`; it requires no external packages.
-/
namespace PrimeWindow

open Lean.Grind
attribute [local instance] Semiring.natCast
open scoped NatCast
variable {R : Type} [CommRing R]

def diff (h : R) : Nat → (R → R) → R → R
  | 0, f, x => f x
  | n+1, f, x => diff h n f (x+h) - diff h n f x

def central (h : R) : Nat → (R → R) → R → R
  | 0, f, x => f x
  | m+1, f, x => central h m f (x+h) - 2 * central h m f x + central h m f (x-h)

def eval : List R → R → R
  | [], _ => 0
  | a :: p, x => a + x * eval p x

/-- Discrete Leibniz rule for one linear factor. -/
theorem diff_linear (h a : R) (f : R → R) (n : Nat) (x : R) :
    diff h (n+1) (fun y => a + y*f y) x =
      x * diff h (n+1) f x + ((n : R) + 1) * h * diff h n f (x+h) := by
  induction n generalizing x with
  | zero => simp only [diff]; grind
  | succ n ih =>
    have cast : ((n+1 : Nat) : R) = (n:R)+1 := by grind
    simp only [diff] at ih ⊢
    rw [ih (x+h), ih x, cast]
    grind

/-- A polynomial with `k` listed coefficients is killed by `k` differences. -/
theorem diff_eval_length (h : R) (p : List R) (x : R) :
    diff h p.length (eval p) x = 0 := by
  induction p generalizing x with
  | nil => rfl
  | cons a p ih =>
    change diff h (p.length+1) (fun y => a + y * eval p y) x = 0
    rw [diff_linear]
    simp only [diff, ih]
    grind

/-- Further forward differences still vanish. -/
theorem diff_eval_of_length_le (h : R) (p : List R) {k : Nat}
    (hk : p.length ≤ k) (x : R) : diff h k (eval p) x = 0 := by
  induction k generalizing x with
  | zero => have e : p.length = 0 := by omega
            rw [← e, diff_eval_length]
  | succ k ih =>
    by_cases e : p.length = k+1
    · rw [← e, diff_eval_length]
    · have shorter : p.length ≤ k := by omega
      simp only [diff, ih shorter]; grind

/-- An even forward difference is a centered difference after translation. -/
theorem central_eq_diff (h : R) (f : R → R) (m : Nat) (x : R) :
    central h m f x = diff h (2*m) f (x - (m:R)*h) := by
  induction m generalizing x with
  | zero => simp only [central, diff]; congr 1; grind
  | succ m ih =>
    have n : 2*(m+1) = (2*m+1)+1 := by omega
    have cast : ((m+1 : Nat) : R) = (m:R)+1 := by grind
    rw [n, cast]
    simp only [central, ih, diff]
    have l : x - ((m:R)+1)*h = x-h - (m:R)*h := by grind
    have c : x - ((m:R)+1)*h + h = x - (m:R)*h := by grind
    have r : x - ((m:R)+1)*h + h + h = x+h - (m:R)*h := by grind
    rw [r,c,l]; grind

/-- In particular the `m` centered second differences in the sine-power
multiplier annihilate every Taylor polynomial of degree strictly below `2*m`. -/
theorem central_kills_taylor (h : R) (p : List R) (m : Nat) (hk : p.length ≤ 2*m) (x : R) :
    central h m (eval p) x = 0 := by
  rw [central_eq_diff, diff_eval_of_length_le h p hk]

/-- The same centered operator on any exponential mode has the Fourier
multiplier `(u - 2 + v)^m`, where `u` and `v` are its two shift factors.
For the complex Fourier mode they are `exp(i*h*t)` and `exp(-i*h*t)`.
Their sum less two equals `-4*sin(h*t/2)^2`. -/
theorem central_on_mode (h u v : R) (f : R → R)
    (forward : ∀ x, f (x+h) = f x * u)
    (backward : ∀ x, f (x-h) = f x * v) (m : Nat) (x : R) :
    central h m f x = f x * (u - 2 + v)^m := by
  induction m generalizing x with
  | zero => simp only [central, Semiring.pow_zero, Semiring.mul_one]
  | succ m ih =>
    simp only [central, ih, forward, backward, Semiring.pow_succ]
    grind

#print axioms central_kills_taylor
#print axioms central_on_mode
end PrimeWindow
