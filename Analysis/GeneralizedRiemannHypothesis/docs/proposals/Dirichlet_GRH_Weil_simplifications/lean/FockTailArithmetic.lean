import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Scalar estimate for the iteration of the Heisenberg commutator. -/
namespace FockTail

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def rising (a : K) : ℕ → K
  | 0 => 1
  | n+1 => a * rising (a+1) n

lemma rising_nonneg {a : K} (ha : 0 ≤ a) (n : ℕ) : 0 ≤ rising a n := by
  induction n generalizing a with
  | zero => simp [rising]
  | succ n ih => exact mul_nonneg ha (ih (a := a+1) (by linarith))

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma rising_last (a : K) (n : ℕ) : rising a (n+1) = (a+n) * rising a n := by
  induction n generalizing a with
  | zero => simp [rising]
  | succ n ih =>
    change a * rising (a+1) (n+1) = (a + ↑(n+1)) * (a * rising (a+1) n)
    rw [ih (a+1)]
    push_cast
    ring

/-- Pair factors equidistant from the arithmetic mean. -/
theorem rising_even_bound (n : ℕ) {a : K} (ha : 1 ≤ a) :
    rising a (2*n) ≤ (a + n - 1/2)^(2*n) := by
  induction n generalizing a with
  | zero => simp [rising]
  | succ n ih =>
    have hx : rising (a+1) (2*n) ≤ ((a+1) + n - 1/2)^(2*n) :=
      ih (by linarith)
    have hp : a * (a + (2*n+1)) ≤ (a + n + 1/2)^2 := by
      nlinarith [sq_nonneg ((n:K) + 1/2)]
    have hz : 0 ≤ rising (a+1) (2*n) := rising_nonneg (by linarith) _
    have he : ((a+1) + n - 1/2) = a+n+1/2 := by ring
    rw [he] at hx
    have h := mul_le_mul hp hx hz (sq_nonneg _)
    rw [show 2*(n+1) = (2*n+1)+1 by omega, rising_last, rising]
    push_cast
    rw [show a+((n:K)+1)-1/2 = a+n+1/2 by ring, pow_succ, pow_succ]
    linarith only [h]

/-- Product of one-step degree costs. -/
def costs (weight : ℕ → K) (d : ℕ) : ℕ → K
  | 0 => 1
  | k+1 => weight d * costs weight (d+1) k

lemma costs_nonneg {weight : ℕ → K} (h : ∀ d, 0 ≤ weight d) (d k : ℕ) :
    0 ≤ costs weight d k := by
  induction k generalizing d with
  | zero => simp [costs]
  | succ k ih => exact mul_nonneg (h _) (ih _)

/-- Abstract two-sided commutator iteration. Use half of each differentiated
term as the left/right operator to absorb the factor 2 in the Weyl phase. -/
theorem commutator_iteration {V : Type*} (degreeNorm : V → K)
    (degree : V → ℕ) (B : V → V → K) (left right : V → V)
    {b y : K} (hb : 0 ≤ b) (hy : 0 ≤ y) (w : ℕ → K) (hw : ∀ d, 0 ≤ w d)
    (hn : ∀ v, 0 ≤ degreeNorm v)
    (base : ∀ p q, B p q ≤ degreeNorm p * degreeNorm q)
    (step : ∀ p q, y * B p q ≤ B (left p) q + B p (right q))
    (leftDeg : ∀ p, degree (left p) ≤ degree p + 1)
    (rightDeg : ∀ p, degree (right p) ≤ degree p + 1)
    (leftNorm : ∀ p d, degree p ≤ d → degreeNorm (left p) ≤ w d * degreeNorm p)
    (rightNorm : ∀ q d, degree q ≤ d → degreeNorm (right q) ≤ b * w d * degreeNorm q)
    (k d : ℕ) (p q : V) (hp : degree p ≤ d) (hq : degree q ≤ d) :
    y^k * B p q ≤ (1+b)^k * costs w d k * (degreeNorm p * degreeNorm q) := by
  induction k generalizing d p q with
  | zero => simpa [costs] using base p q
  | succ k ih =>
    let C := (1+b)^k * costs w (d+1) k
    have hC : 0 ≤ C := mul_nonneg (pow_nonneg (by linarith) _) (costs_nonneg hw _ _)
    have hl := ih (d+1) (left p) q (by grind) (by omega)
    have hr := ih (d+1) p (right q) (by omega) (by grind)
    calc
      y^(k+1)*B p q = y^k * (y * B p q) := by ring
      _ ≤ y^k * (B (left p) q + B p (right q)) :=
        mul_le_mul_of_nonneg_left (step p q) (pow_nonneg hy _)
      _ ≤ C * (degreeNorm (left p)*degreeNorm q) +
          C * (degreeNorm p*degreeNorm (right q)) := by rw [mul_add]; exact add_le_add hl hr
      _ ≤ C * ((w d * degreeNorm p)*degreeNorm q) +
          C * (degreeNorm p*(b*w d*degreeNorm q)) :=
        add_le_add (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (leftNorm _ _ hp) (hn _)) hC)
          (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (rightNorm _ _ hq) (hn _)) hC)
      _ = _ := by simp only [C, costs, pow_succ]; ring

end FockTail

#print axioms FockTail.rising_even_bound
#print axioms FockTail.commutator_iteration
