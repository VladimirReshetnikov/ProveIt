import Lean

/-!
# Frobenius descent for additive cochains

This file uses only Lean's own library.  Its theorem is conditional on explicitly
listed algebraic data: no period-ring, topological or GRH-specific result is
assumed implicitly.  `G` needs only multiplication and compatible action maps.

The differential convention is
  d0(y)(g) = g(y) - y,
  d1(f)(g,h) = g(f(h)) - f(gh) + f(g).
-/

namespace CupTransgression

open Lean.Grind

universe u v w

/-- An additive map, with its two laws exposed for elementary rewriting. -/
structure AddMap (A : Type v) (Q : Type w) [IntModule A] [IntModule Q] where
  toFun : A → Q
  map_add : ∀ a b, toFun (a + b) = toFun a + toFun b
  map_sub : ∀ a b, toFun (a - b) = toFun a - toFun b

instance {A : Type v} {Q : Type w} [IntModule A] [IntModule Q] :
    CoeFun (AddMap A Q) (fun _ => A → Q) := ⟨AddMap.toFun⟩

/-- The additive action laws used by the inhomogeneous cochain differential. -/
structure AddAction (G : Type u) (Q : Type w) [Mul G] [IntModule Q] where
  act : G → Q → Q
  map_add : ∀ g a b, act g (a + b) = act g a + act g b
  map_sub : ∀ g a b, act g (a - b) = act g a - act g b
  mul_act : ∀ g h a, act (g * h) a = act g (act h a)

variable {G : Type u} {A : Type v} {Q : Type w}
variable [Mul G] [IntModule A] [IntModule Q]

def d0 (ρ : AddAction G Q) (y : Q) (g : G) : Q := ρ.act g y - y

def d1 (ρ : AddAction G Q) (f : G → Q) (g h : G) : Q :=
  ρ.act g (f h) - f (g * h) + f g

/-- The coboundary of a zero-cochain is a one-cocycle. -/
theorem d1_d0 (ρ : AddAction G Q) (y : Q) (g h : G) :
    d1 ρ (d0 ρ y) g h = 0 := by
  simp only [d0, d1, ρ.map_sub, ρ.mul_act]
  grind

/-- Adding a coboundary does not change the two-cochain differential. -/
theorem d1_add_d0 (ρ : AddAction G Q) (f : G → Q) (y : Q) (g h : G) :
    d1 ρ (fun g => f g + d0 ρ y g) g h = d1 ρ f g h := by
  simp only [d0, d1, ρ.map_add, ρ.map_sub, ρ.mul_act]
  grind

/-- A commuting additive endomorphism commutes with the zero-cochain differential. -/
theorem frobenius_d0 (ρ : AddAction G Q) (φ : AddMap Q Q)
    (hcomm : ∀ g q, φ (ρ.act g q) = ρ.act g (φ q)) (y : Q) (g : G) :
    φ (d0 ρ y g) - d0 ρ y g = d0 ρ (φ y - y) g := by
  simp only [d0, φ.map_sub, ρ.map_sub, hcomm]
  grind

/-- Correcting the stated Frobenius defect produces a Frobenius-fixed cochain. -/
theorem corrected_fixed (ρ : AddAction G Q) (φ : AddMap Q Q)
    (hcomm : ∀ g q, φ (ρ.act g q) = ρ.act g (φ q))
    (f : G → Q) (c y : Q)
    (hy : φ y - y = c)
    (hdefect : ∀ g, φ (f g) - f g = -d0 ρ c g) (g : G) :
    φ (f g + d0 ρ y g) = f g + d0 ρ y g := by
  have hzero : φ (d0 ρ y g) - d0 ρ y g = d0 ρ c g := by
    rw [frobenius_d0 ρ φ hcomm, hy]
  have hdef := hdefect g
  rw [φ.map_add]
  grind

/--
Frobenius transgression with an explicit corrected lift.

If `d1 f = i z`, the Frobenius defect of `f` is `-d0 c`, the map
`φ - 1` is surjective, and every Frobenius-fixed element is in the image
of the equivariant additive injection `i`, then `z` is an actual
additive coboundary in `A`.  The theorem also returns the correction `y`
and the identity `i (κ g) = f g + d0 y g`.
-/
theorem descent
    (ρA : AddAction G A) (ρQ : AddAction G Q)
    (i : AddMap A Q)
    (hinj : ∀ a b, i a = i b → a = b)
    (hequiv : ∀ g a, i (ρA.act g a) = ρQ.act g (i a))
    (φ : AddMap Q Q)
    (hcomm : ∀ g q, φ (ρQ.act g q) = ρQ.act g (φ q))
    (hfixed : ∀ q, φ q = q → ∃ a, i a = q)
    (hsurj : ∀ c, ∃ y, φ y - y = c)
    (f : G → Q) (z : G → G → A) (c : Q)
    (hdiff : ∀ g h, d1 ρQ f g h = i (z g h))
    (hdefect : ∀ g, φ (f g) - f g = -d0 ρQ c g) :
    ∃ (y : Q) (κ : G → A),
      φ y - y = c ∧
      (∀ g, i (κ g) = f g + d0 ρQ y g) ∧
      (∀ g h, d1 ρA κ g h = z g h) := by
  classical
  obtain ⟨y, hy⟩ := hsurj c
  have hex (g : G) : ∃ a, i a = f g + d0 ρQ y g :=
    hfixed _ (corrected_fixed ρQ φ hcomm f c y hy hdefect g)
  let κ : G → A := fun g => Classical.choose (hex g)
  have hκ (g : G) : i (κ g) = f g + d0 ρQ y g := Classical.choose_spec (hex g)
  refine ⟨y, κ, hy, hκ, ?_⟩
  intro g h
  apply hinj
  calc
    i (d1 ρA κ g h) = d1 ρQ (fun g => i (κ g)) g h := by
      simp only [d1, i.map_add, i.map_sub, hequiv]
    _ = d1 ρQ (fun g => f g + d0 ρQ y g) g h := by simp only [hκ]
    _ = d1 ρQ f g h := d1_add_d0 ρQ f y g h
    _ = i (z g h) := hdiff g h

end CupTransgression

#print axioms CupTransgression.d1_d0
#print axioms CupTransgression.corrected_fixed
#print axioms CupTransgression.descent
