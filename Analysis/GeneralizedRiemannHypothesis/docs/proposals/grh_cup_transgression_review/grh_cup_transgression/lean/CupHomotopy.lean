import Lean

/-!
The algebraic cup-homotopy and safe-edge identities, independent of Mathlib.
`Lean.Grind.IntModule` is an additive commutative group with its integer action.
No ring structure on the pairing target is assumed.

This file proves generic algebra, not the ProveIt crystalline adapter.
-/

namespace CupHomotopy
open Lean.Grind

structure Action (G M : Type) [Mul G] [IntModule M] where
  act : G → M → M
  add : ∀ g x y, act g (x + y) = act g x + act g y
  sub : ∀ g x y, act g (x - y) = act g x - act g y
  mul : ∀ g h x, act (g * h) x = act g (act h x)

structure Pairing (G U V Q : Type) [Mul G]
    [IntModule U] [IntModule V] [IntModule Q]
    (AU : Action G U) (AV : Action G V) (AQ : Action G Q) where
  pair : U → V → Q
  add_left : ∀ x y z, pair (x + y) z = pair x z + pair y z
  sub_left : ∀ x y z, pair (x - y) z = pair x z - pair y z
  add_right : ∀ x y z, pair x (y + z) = pair x y + pair x z
  sub_right : ∀ x y z, pair x (y - z) = pair x y - pair x z
  equivariant : ∀ g x y, AQ.act g (pair x y) = pair (AU.act g x) (AV.act g y)

variable {G U V Q : Type} [Mul G]
  [IntModule U] [IntModule V] [IntModule Q]
  {AU : Action G U} {AV : Action G V} {AQ : Action G Q}

def defect (A : Action G U) (a : G → U) (u : U) (g : G) : U :=
  a g + A.act g u - u

def coboundary (A : Action G Q) (f : G → Q) (g h : G) : Q :=
  A.act g (f h) - f (g * h) + f g

def homotopy (B : Pairing G U V Q AU AV AQ) (a : G → U) (b : G → V)
    (u : U) (v : V) (g : G) : Q :=
  B.pair (a g) (AV.act g v) - B.pair u (defect AV b v g)

theorem cup_homotopy (B : Pairing G U V Q AU AV AQ)
    (a : G → U) (b : G → V)
    (ha : ∀ g h, a (g * h) = a g + AU.act g (a h))
    (hb : ∀ g h, b (g * h) = b g + AV.act g (b h))
    (u : U) (v : V) (g h : G) :
    coboundary AQ (homotopy B a b u v) g h =
      B.pair (a g) (AV.act g (b h)) -
        B.pair (defect AU a u g) (AV.act g (defect AV b v h)) := by
  simp only [coboundary, homotopy, defect, ha, hb,
    AQ.add, AQ.sub, B.equivariant, AV.add, AV.sub, AV.mul,
    B.add_left, B.sub_left, B.add_right, B.sub_right]
  grind

theorem horizontal_transport (B : Pairing G U V Q AU AV AQ)
    (a : G → U) (b : G → V) (u u' : U) (v : V) (g : G)
    (hsafe : B.pair (u' - u) (defect AV b v g) = 0) :
    homotopy B a b u' v g = homotopy B a b u v g := by
  simp only [B.sub_left] at hsafe
  unfold homotopy
  grind

theorem vertical_transport (B : Pairing G U V Q AU AV AQ)
    (a : G → U) (b : G → V) (u : U) (v v' : V) (g : G)
    (hsafe : B.pair (defect AU a u g) (AV.act g (v' - v)) = 0) :
    homotopy B a b u v' g = homotopy B a b u v g +
      (AQ.act g (B.pair u (v - v')) - B.pair u (v - v')) := by
  simp only [homotopy, defect, AQ.sub, B.equivariant, AV.sub,
    B.add_left, B.sub_left, B.add_right, B.sub_right] at hsafe ⊢
  grind

theorem cup_eq_coboundary_of_safe_defects (B : Pairing G U V Q AU AV AQ)
    (a : G → U) (b : G → V)
    (ha : ∀ g h, a (g * h) = a g + AU.act g (a h))
    (hb : ∀ g h, b (g * h) = b g + AV.act g (b h))
    (u : U) (v : V)
    (hsafe : ∀ g h, B.pair (defect AU a u g) (AV.act g (defect AV b v h)) = 0)
    (g h : G) :
    coboundary AQ (homotopy B a b u v) g h = B.pair (a g) (AV.act g (b h)) := by
  rw [cup_homotopy B a b ha hb, hsafe]
  grind

/-- Frobenius on a homotopy is the homotopy at the Frobenius-moved endpoints. -/
theorem frobenius_homotopy (B : Pairing G U V Q AU AV AQ)
    (a : G → U) (b : G → V) (φU : U → U) (φV : V → V) (φQ : Q → Q)
    (hQsub : ∀ x y, φQ (x - y) = φQ x - φQ y)
    (hVadd : ∀ x y, φV (x + y) = φV x + φV y)
    (hVsub : ∀ x y, φV (x - y) = φV x - φV y)
    (hpair : ∀ x y, φQ (B.pair x y) = B.pair (φU x) (φV y))
    (hcomm : ∀ g y, φV (AV.act g y) = AV.act g (φV y))
    (hfixa : ∀ g, φU (a g) = a g) (hfixb : ∀ g, φV (b g) = b g)
    (u : U) (v : V) (g : G) :
    φQ (homotopy B a b u v g) = homotopy B a b (φU u) (φV v) g := by
  simp only [homotopy, defect, hQsub, hVadd, hVsub, hpair, hcomm, hfixa, hfixb]

end CupHomotopy

#print axioms CupHomotopy.cup_homotopy
#print axioms CupHomotopy.horizontal_transport
#print axioms CupHomotopy.vertical_transport
#print axioms CupHomotopy.cup_eq_coboundary_of_safe_defects
#print axioms CupHomotopy.frobenius_homotopy
