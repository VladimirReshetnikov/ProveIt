import Lean

/-!
# Finite transport of cochains by coboundaries

A standalone checked algebraic component for the proposed GRH proof refactoring.
This file uses only Lean's bundled library, not Mathlib or the ProveIt sources.
The indexing type `G` need not have a group structure: additivity of each map
`act g` suffices for this finite telescoping argument.

A certificate `Transports act f₀ f₁ q` means `f₁ = f₀ + δq`, where
`δq(g) = act g q - q`. A finite chain has the sum of its edge certificates as
its endpoint certificate. In the application, each safe first-coordinate move
has certificate zero and each safe second-coordinate move has its bilinear
potential as certificate. The crystalline and safety adapters are not proved
in this independent module.
-/

open Lean.Grind

namespace PathTransport

variable {G Q : Type} [IntModule Q]

/-- Degree-zero inhomogeneous coboundary for a family of additive maps. -/
def coboundary (act : G → Q → Q) (q : Q) (g : G) : Q := act g q - q

/-- Exact cochain transport, retaining the potential as an explicit certificate. -/
def Transports (act : G → Q → Q) (f₀ f₁ : G → Q) (q : Q) : Prop :=
  ∀ g, f₁ g = f₀ g + coboundary act q g

variable (act : G → Q → Q)
  (map_add : ∀ (g : G) (a b : Q), act g (a + b) = act g a + act g b)

include map_add

theorem map_zero (g : G) : act g 0 = 0 := by
  have h := map_add g 0 0
  have hzero : (0 : Q) + 0 = 0 := by grind
  rw [hzero] at h
  grind

theorem map_neg (g : G) (q : Q) : act g (-q) = -act g q := by
  have h := map_add g q (-q)
  have hz := map_zero act map_add g
  have hcancel : q + -q = 0 := by grind
  rw [hcancel] at h
  grind

theorem coboundary_zero (g : G) : coboundary act 0 g = 0 := by
  unfold coboundary
  have h := map_zero act map_add g
  grind

theorem coboundary_add (q r : Q) (g : G) :
    coboundary act (q + r) g = coboundary act q g + coboundary act r g := by
  unfold coboundary
  have h := map_add g q r
  grind

theorem coboundary_neg (q : Q) (g : G) :
    coboundary act (-q) g = -coboundary act q g := by
  unfold coboundary
  have h := map_neg act map_add g q
  grind

theorem transports_refl (f : G → Q) : Transports act f f 0 := by
  intro g
  have h := coboundary_zero act map_add g
  grind

theorem transports_symm {f₀ f₁ : G → Q} {q : Q}
    (h : Transports act f₀ f₁ q) : Transports act f₁ f₀ (-q) := by
  intro g
  have hg := h g
  have hn := coboundary_neg act map_add q g
  grind

theorem transports_trans {f₀ f₁ f₂ : G → Q} {q r : Q}
    (h₀₁ : Transports act f₀ f₁ q) (h₁₂ : Transports act f₁ f₂ r) :
    Transports act f₀ f₂ (q + r) := by
  intro g
  have h₀ := h₀₁ g
  have h₁ := h₁₂ g
  have ha := coboundary_add act map_add q r g
  grind

/-- A finite path whose edges each carry an exact transport potential. -/
inductive Chain (act : G → Q → Q) : (G → Q) → (G → Q) → List Q → Prop where
  | nil (f : G → Q) : Chain act f f []
  | cons {f₀ f₁ f₂ : G → Q} {q : Q} {qs : List Q}
      (head : Transports act f₀ f₁ q) (tail : Chain act f₁ f₂ qs) :
      Chain act f₀ f₂ (q :: qs)

/-- The endpoint certificate of any finite path is the sum of its edge potentials. -/
theorem chain_sum {f₀ f₁ : G → Q} {qs : List Q}
    (h : Chain act f₀ f₁ qs) : Transports act f₀ f₁ qs.sum := by
  induction h with
  | nil f => exact transports_refl act map_add f
  | cons head tail ih =>
    exact transports_trans act map_add head ih

/-- The first `n` edge potentials, accumulated without any finite-set library. -/
def prefixSum (q : Nat → Q) : Nat → Q
  | 0 => 0
  | n + 1 => prefixSum q n + q n

/-- A pointwise, bounded-length form of the finite-path telescope. -/
theorem telescope (F : Nat → G → Q) (q : Nat → Q) (n : Nat)
    (hstep : ∀ k, k < n → Transports act (F k) (F (k + 1)) (q k)) :
    Transports act (F 0) (F n) (prefixSum q n) := by
  induction n with
  | zero => exact transports_refl act map_add (F 0)
  | succ n ih =>
    have hprefix : ∀ k, k < n → Transports act (F k) (F (k + 1)) (q k) := by
      intro k hk
      exact hstep k (Nat.lt_trans hk (Nat.lt_succ_self n))
    exact transports_trans act map_add (ih hprefix) (hstep n (Nat.lt_succ_self n))

end PathTransport

#print axioms PathTransport.transports_refl
#print axioms PathTransport.transports_symm
#print axioms PathTransport.transports_trans
#print axioms PathTransport.chain_sum
#print axioms PathTransport.telescope
