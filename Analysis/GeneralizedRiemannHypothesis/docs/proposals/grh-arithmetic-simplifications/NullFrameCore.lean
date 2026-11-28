import Std

/-!
Certificates for the sequential null-frame construction. The arithmetic is in
units of v(π)/q, with q = p^e. The row lemma applies to the reduction ring
O/(π). The specialization to the ProveIt matrices is given in the paper.
-/

namespace NullFrame

/-- Source counts are unscaled. All partner counts have already been
multiplied by q. The flag is true if the partner is unmarked. -/
def sourceCost (a b k c : Nat) := b + min a (k + c)
def partnerCost (a r n d : Nat) (unmarked : Bool) :=
  n + min d (r + if unmarked then a else 0)
def oldCost (a r b k c n : Nat) := min a (k + c) + r + min b n

/-- The construction may minimize over both orientations for every edge. -/
theorem cost_le (a r b k d n : Nat) (unmarked : Bool) :
    let c := if unmarked then d else 0
    min (sourceCost a b k c) (partnerCost a r n d unmarked) ≤ oldCost a r b k c n := by
  cases unmarked <;> simp [sourceCost, partnerCost, oldCost] <;> omega

/-- In each orientation we either scale the singleton too or kill its pairing
on the other side. The two flags for height say whether that height is one. -/
def exempt (ls rs lm rm : Bool) : Bool := ls && (lm || (rs && rm))
def sourcePolicy (scale ls rs lm rm : Bool) : Bool :=
  (!ls || (scale && !lm)) || (!scale && (!rs || !rm))
def partnerPolicy (scale ls rs lm rm : Bool) : Bool :=
  (!rs || scale) || (!scale && (!ls || (!lm && !rm)))

theorem source_covers : ∀ scale ls rs lm rm : Bool,
    exempt ls rs lm rm = false → sourcePolicy scale ls rs lm rm = true := by decide
theorem partner_covers : ∀ scale ls rs lm rm : Bool,
    exempt ls rs lm rm = false → partnerPolicy scale ls rs lm rm = true := by decide

section Rows

variable {K V : Type}
variable (zeroK : K) (addK mulK : K → K → K) (frob : K → K)
variable (zeroV : V) (addV : V → V → V) (scaleV : K → V → V)
variable (pair : V → V → K)

/-- An integral linear combination of rows; coefficients and row entries
may both be reduced before using the zero-pairing lemma. -/
def combine (xs : List (K × V)) : V :=
  xs.foldr (fun t z => addV (scaleV t.1 t.2) z) zeroV

/-- If all old row-pairs vanish, all pairs of independent row combinations
vanish. No injectivity of Frobenius or invertibility of either row change
is needed. -/
theorem combine_vanish
    (add_zero : addK zeroK zeroK = zeroK) (mul_zero : ∀ a, mulK a zeroK = zeroK)
    (zero_left : ∀ y, pair zeroV y = zeroK) (zero_right : ∀ x, pair x zeroV = zeroK)
    (add_left : ∀ x y z, pair (addV x y) z = addK (pair x z) (pair y z))
    (add_right : ∀ x y z, pair x (addV y z) = addK (pair x y) (pair x z))
    (scale_left : ∀ c x y, pair (scaleV c x) y = mulK (frob c) (pair x y))
    (scale_right : ∀ c x y, pair x (scaleV c y) = mulK c (pair x y))
    (xs ys : List (K × V)) (hz : ∀ x ∈ xs, ∀ y ∈ ys, pair x.2 y.2 = zeroK) :
    pair (combine zeroV addV scaleV xs) (combine zeroV addV scaleV ys) = zeroK := by
  have right (x : V) (hl : ∀ y ∈ ys, pair x y.2 = zeroK) :
      pair x (combine zeroV addV scaleV ys) = zeroK := by
    clear hz
    induction ys with
    | nil => exact zero_right x
    | cons y rest ih =>
      simp only [combine, List.foldr_cons, add_right, scale_right]
      rw [hl y (by simp), mul_zero, ← combine, ih (fun t ht => hl t (by simp [ht])), add_zero]
  induction xs with
  | nil => exact zero_left _
  | cons x rest ih =>
    simp only [combine, List.foldr_cons, add_left, scale_left]
    change addK (mulK (frob x.1) (pair x.2 (combine zeroV addV scaleV ys)))
      (pair (combine zeroV addV scaleV rest) (combine zeroV addV scaleV ys)) = zeroK
    rw [right x.2 (hz x (by simp)), mul_zero, ih (fun t ht => hz t (by simp [ht])), add_zero]

end Rows

#print axioms cost_le
#print axioms combine_vanish
#print axioms source_covers
#print axioms partner_covers

end NullFrame
