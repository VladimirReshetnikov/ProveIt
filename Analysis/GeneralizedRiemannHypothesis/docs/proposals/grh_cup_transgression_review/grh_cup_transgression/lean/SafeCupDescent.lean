import CupHomotopy
import PathTransport
import CochainDescent

/-!
# Composition of cup homotopy, finite transport and Frobenius descent

This is an abstract algebraic theorem, not an integration into ProveIt.
Safe geometric edges give the transport certificates below.  A finite chain
from the Frobenius-moved endpoints back to the original endpoints then supplies
the correction used by `CupTransgression.descent`.
-/

namespace SafeCupDescent
open Lean.Grind CupHomotopy

variable {G U V Q A : Type} [Mul G]
  [IntModule U] [IntModule V] [IntModule Q] [IntModule A]
  {AU : Action G U} {AV : Action G V} {AQ : Action G Q}

def asAddAction (ρ : Action G Q) : CupTransgression.AddAction G Q where
  act := ρ.act
  map_add := ρ.add
  map_sub := ρ.sub
  mul_act := ρ.mul

theorem horizontal_certificate (B : Pairing G U V Q AU AV AQ)
    (a : G → U) (b : G → V) (u u' : U) (v : V)
    (hsafe : ∀ g, B.pair (u' - u) (defect AV b v g) = 0) :
    PathTransport.Transports AQ.act
      (homotopy B a b u v) (homotopy B a b u' v) 0 := by
  intro g
  have he := horizontal_transport B a b u u' v g (hsafe g)
  have hz := PathTransport.coboundary_zero AQ.act AQ.add g
  grind

theorem vertical_certificate (B : Pairing G U V Q AU AV AQ)
    (a : G → U) (b : G → V) (u : U) (v v' : V)
    (hsafe : ∀ g, B.pair (defect AU a u g) (AV.act g (v' - v)) = 0) :
    PathTransport.Transports AQ.act
      (homotopy B a b u v) (homotopy B a b u v') (B.pair u (v - v')) := by
  intro g
  exact vertical_transport B a b u v v' g (hsafe g)

/-- The source's four-corner pattern is one instance of the finite-chain interface. -/
theorem four_move_chain (B : Pairing G U V Q AU AV AQ)
    (a : G → U) (b : G → V) (u₀ w u : U) (v₀ w' v : V)
    (h₁ : ∀ g, B.pair (w - u₀) (defect AV b v₀ g) = 0)
    (h₂ : ∀ g, B.pair (defect AU a w g) (AV.act g (w' - v₀)) = 0)
    (h₃ : ∀ g, B.pair (u - w) (defect AV b w' g) = 0)
    (h₄ : ∀ g, B.pair (defect AU a u g) (AV.act g (v - w')) = 0) :
    PathTransport.Chain AQ.act
      (homotopy B a b u₀ v₀) (homotopy B a b u v)
      [0, B.pair w (v₀ - w'), 0, B.pair u (w' - v)] :=
  .cons (horizontal_certificate B a b u₀ w v₀ h₁)
    (.cons (vertical_certificate B a b w v₀ w' h₂)
      (.cons (horizontal_certificate B a b w u w' h₃)
        (.cons (vertical_certificate B a b u w' v h₄) (.nil _))))

/--
Full abstract composition.  The finite path contributes exactly `qs.sum`;
there is no division by the path length or by a characteristic.

`hcup` identifies the original cup with a two-cochain in the constant module.
`hsafe` kills the translated cup.  The period-ring, topological, and crystalline
proofs which furnish these hypotheses are not part of this theorem.
-/
theorem descent_of_chain
    (B : Pairing G U V Q AU AV AQ) (a : G → U) (b : G → V)
    (ha : ∀ g h, a (g * h) = a g + AU.act g (a h))
    (hb : ∀ g h, b (g * h) = b g + AV.act g (b h))
    (u : U) (v : V)
    (hsafe : ∀ g h, B.pair (defect AU a u g) (AV.act g (defect AV b v h)) = 0)
    (ρA : CupTransgression.AddAction G A) (i : CupTransgression.AddMap A Q)
    (hinj : ∀ x y, i x = i y → x = y)
    (hequiv : ∀ g x, i (ρA.act g x) = AQ.act g (i x))
    (φU : U → U) (φV : CupTransgression.AddMap V V)
    (φQ : CupTransgression.AddMap Q Q)
    (hpair : ∀ x y, φQ (B.pair x y) = B.pair (φU x) (φV y))
    (hcommV : ∀ g y, φV (AV.act g y) = AV.act g (φV y))
    (hcommQ : ∀ g q, φQ (AQ.act g q) = AQ.act g (φQ q))
    (hfixa : ∀ g, φU (a g) = a g) (hfixb : ∀ g, φV (b g) = b g)
    (hfixed : ∀ q, φQ q = q → ∃ x, i x = q)
    (hsurj : ∀ q, ∃ y, φQ y - y = q)
    (z : G → G → A) (hcup : ∀ g h, B.pair (a g) (AV.act g (b h)) = i (z g h))
    (qs : List Q)
    (hpath : PathTransport.Chain AQ.act
      (homotopy B a b (φU u) (φV v)) (homotopy B a b u v) qs) :
    ∃ (y : Q) (κ : G → A),
      φQ y - y = qs.sum ∧
      (∀ g, i (κ g) = homotopy B a b u v g + (AQ.act g y - y)) ∧
      (∀ g h, CupTransgression.d1 ρA κ g h = z g h) := by
  have hdiff (g h : G) :
      CupTransgression.d1 (asAddAction AQ) (homotopy B a b u v) g h = i (z g h) := by
    exact (cup_eq_coboundary_of_safe_defects B a b ha hb u v hsafe g h).trans (hcup g h)
  have hdefect (g : G) :
      φQ (homotopy B a b u v g) - homotopy B a b u v g =
        -CupTransgression.d0 (asAddAction AQ) qs.sum g := by
    have ht := PathTransport.chain_sum AQ.act AQ.add hpath g
    have hf := frobenius_homotopy B a b φU φV φQ φQ.map_sub φV.map_add φV.map_sub
      hpair hcommV hfixa hfixb u v g
    simp only [PathTransport.coboundary, CupTransgression.d0, asAddAction] at ht ⊢
    grind
  exact CupTransgression.descent ρA (asAddAction AQ) i hinj hequiv φQ hcommQ
    hfixed hsurj (homotopy B a b u v) z qs.sum hdiff hdefect

end SafeCupDescent

#print axioms SafeCupDescent.four_move_chain
#print axioms SafeCupDescent.descent_of_chain
