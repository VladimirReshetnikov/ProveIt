import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Core.OrderCertificates

/-! # The signed comparison in the original main inequality

The two volume bounds have the same signed volume and gain. All
quantities are natural codes with one common positive denominator. The
chain remainder is represented by its positive and negative terms.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSignedComparison

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def upperVolume (r H U t s vp vm gp gm e : PTm n) : Fm PTm n :=
  le (vp+r*t+two*r*gm) (vm+r*H+r*s+r*U+two*r*gp+e)

def lowerVolume (r v H U vp vm gp gm e : PTm n) : Fm PTm n :=
  le (v*H+two*r*gp+vm) (vp+num 9*v*U+two*r*gm+e)

/-- Cancel the common signed volume and gain, retaining the exact
codimension contribution. -/
theorem retained {r v H U t s vp vm gp gm eu el : PTm n}
    (hu : Γ ⊢[PRAAx] upperVolume r H U t s vp vm gp gm eu)
    (hl : Γ ⊢[PRAAx] lowerVolume r v H U vp vm gp gm el) :
    Γ ⊢[PRAAx] le (r*t+v*H) (r*s+r*H+r*U+num 9*v*U+eu+el) := by
  unfold upperVolume at hu
  unfold lowerVolume at hl
  ipra_le sl hu + sl hl

/-- Read the exact original rank fraction after clearing the denominator
(2x_1^2 b+1). The ten-elevenths rank bound follows under the source
scale guard. -/
theorem original_rank_budget (r v x₁ b : PTm n)
    (hrv : Γ ⊢[PRAAx] le r v) (hx : Γ ⊢[PRAAx] le one x₁) (hb : Γ ⊢[PRAAx] le (num 5) b)
    (h : Γ ⊢[PRAAx] le ((two*(x₁*x₁)*b)*v) ((two*(x₁*x₁)*b+one)*r)) :
    Γ ⊢[PRAAx] le (num 10*v) (num 11*r) := by
  let D := two*(x₁*x₁)*b
  let c := monus v r
  have eq : Γ ⊢[PRAAx] v ≐ r+c := eq_add_of_le hrv
  have hSq : Γ ⊢[PRAAx] le one (x₁*x₁) := Common.one_le_mul _ _ hx hx
  have wide : Γ ⊢[PRAAx] le (num 10) D :=
    le_congr (by ipra_ring) (.eqRefl _)
      (Common.mul_le_mul (mul_le_mul_left two hSq) hb)
  have expand : Γ ⊢[PRAAx] D*v ≐ D*c+D*r :=
    (congrMul (.eqRefl _) eq).eqTrans (by ipra_ring)
  have oc : Γ ⊢[PRAAx] le (D*c) r :=
    le_of_add_le_add_right (le_congr expand (by dsimp only [D]; ipra_ring) h)
  have p : Γ ⊢[PRAAx] le (num 10*c) r := le_trans (mul_le_mul_right c wide) oc
  have read : Γ ⊢[PRAAx] num 10*v ≐ num 10*c+num 10*r :=
    (congrMul (.eqRefl _) eq).eqTrans (by ipra_ring)
  exact le_congr read.eqSymm (by ipra_ring) (add_le_add_right (num 10*r) p)

/-- The original rank and an explicit allowance for both rounded rows
pay the arithmetic comparison at the constant eleven. -/
theorem main_inequality {r v H U t s vp vm gp gm eu el : PTm n}
    (hr : Γ ⊢[PRAAx] le one r) (hrv : Γ ⊢[PRAAx] le r v)
    (hcard : Γ ⊢[PRAAx] le (num 10*v) (num 11*r))
    (herror : Γ ⊢[PRAAx] le (num 10*(eu+el)) (r*U))
    (hu : Γ ⊢[PRAAx] upperVolume r H U t s vp vm gp gm eu)
    (hl : Γ ⊢[PRAAx] lowerVolume r v H U vp vm gp gm el) :
    Γ ⊢[PRAAx] le t (s+num 11*U) := by
  let A := r*H+r*U+num 9*v*U+eu+el
  let B := v*H+num 11*r*U
  have reserve : Γ ⊢[PRAAx] le A B := by
    have h01 := mul_le_mul_right (num 10*H) hrv
    have h02 := mul_le_mul_right (num 9*U) hcard
    have scaled : Γ ⊢[PRAAx] le (num 10*A) (num 10*B) := by
      dsimp only [A,B]
      ipra_le sl h01 + sl h02 + sl herror
    exact Common.mul_cancel_le (Common.one_le_succ (num 9)) scaled
  have rows := retained hu hl
  have sum : Γ ⊢[PRAAx] le (r*t+v*H) (r*(s+num 11*U)+v*H) := by
    dsimp only [A,B] at reserve
    ipra_le sl rows + sl reserve
  exact Common.mul_cancel_le hr (le_of_add_le_add_right sum)

/-- The source rank fraction and its two signed volume estimates imply
the rounded comparison at one scale, all in one iPRA context. -/
theorem main_inequality_from_original_rank
    {r v H U t s vp vm gp gm eu el x₁ b : PTm n}
    (hr : Γ ⊢[PRAAx] le one r) (hrv : Γ ⊢[PRAAx] le r v)
    (hx : Γ ⊢[PRAAx] le one x₁) (hb : Γ ⊢[PRAAx] le (num 5) b)
    (hcard : Γ ⊢[PRAAx] le ((two*(x₁*x₁)*b)*v) ((two*(x₁*x₁)*b+one)*r))
    (herror : Γ ⊢[PRAAx] le (num 10*(eu+el)) (r*U))
    (hu : Γ ⊢[PRAAx] upperVolume r H U t s vp vm gp gm eu)
    (hl : Γ ⊢[PRAAx] lowerVolume r v H U vp vm gp gm el) :
    Γ ⊢[PRAAx] le t (s+num 11*U) :=
  main_inequality hr hrv (original_rank_budget r v x₁ b hrv hx hb hcard) herror hu hl

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSignedComparison
